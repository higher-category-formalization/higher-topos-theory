module

public import HigherToposTheory.Chapter7.CellLikeShapeEquivalence
public import HigherToposTheory.Chapter7.HeytingPushforwardCounterexample
public import HigherToposTheory.Chapter7.ToposShape.AlgebraicLocalSystemsProjection

import HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.LeftMappingSpaces
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter3.CatInfinityMappingSpaces
import HigherToposTheory.Chapter4.LimitSectionCriterion
import HigherToposTheory.Chapter5.DiagramsIntoTruncated
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.FiniteLimitCompletionSelectedFibers
import HigherToposTheory.Chapter6.InfinityToposGiraudAxioms
import HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SpacesArrowExactnessModel
import HigherToposTheory.Chapter6.SpacesSubobjectClassifier
import HigherToposTheory.Chapter6.SphereHomotopyGroupsDiagonal
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.TopologicalLocalizations.TransfiniteDiagrams
import HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import HigherToposTheory.Chapter7.CellLikeArbitraryBaseConverse
import HigherToposTheory.Chapter7.ClosedSubspaceClosedComplement
import HigherToposTheory.Chapter7.ClosedSubtoposPullback
import HigherToposTheory.Chapter7.GeometricMorphismImageTopos
import HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherToposTheory.Chapter7.SheafPullbackSections
import HigherToposTheory.Chapter7.SheafTopos
import HigherToposTheory.Chapter7.SpacesPointClasses
import HigherToposTheory.Chapter7.UniversalColimitProducts
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import Mathlib.SetTheory.Ordinal.Topology
import Mathlib.Topology.Order.SuccPred
import all HigherToposTheory.Chapter1.SimplicialGeometricComponents
import all HigherToposTheory.Chapter5.DiagramsIntoTruncated
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter6.FiniteLimitCompletionComponents
import all HigherToposTheory.Chapter6.InfinitySubobjects
import all HigherToposTheory.Chapter6.SubterminalEdgeDetection
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms
import all HigherToposTheory.Chapter7.SpaceSheafSubterminalOpens
import all HigherToposTheory.Chapter7.ToposShape.CofilteredSliceLimitReceiver
import all HigherToposTheory.Chapter7.ToposShape.ShapeFunctor
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections

/-!
# An algebraic geometric morphism not arising from a Pro-space (HTT Remark 7.1.6.13)

Formalization of the full statement of
[HTT Remark 7.1.6.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=734)
(April 9, 2017 IAS edition, printed p. 716, PDF p. 734):

1. **Forward clause** (already mounted in
   `HigherToposTheory.Chapter7.ToposShape.AlgebraicLocalSystemsProjection`): for every Pro-space
   `F : 𝒮 ⟶ 𝒮`, the local-systems diagram `printedLocalSystemsDiagram F ψ` admits a limit cone in
   `RTop` preserved in `Ĉat∞`, and for every such limit cone the canonical geometric morphism
   `𝒮_{/X̂} ⟶ 𝒮` is algebraic (`GeometricMorphism.IsAlgebraic`).
2. **Converse-failure clause**: let `OrdinalSpace.{u} := Set.Iio (Ordinal.omega.{u} 1)` be the
   ordinal space `[0, ω₁)` with the subspace topology inherited from `Ordinal.{u}`.
   - Because `[0, ω₁)` has a basis of clopen subsets, the global-sections geometric morphism
     `Γ : Shv([0, ω₁)) ⟶ 𝒮` (and hence every geometric morphism `Shv([0, ω₁)) ⟶ 𝒮`) is algebraic.
   - For any `T₁` small topological space `X` whose sheaf ∞-topos `Shv(X)` is categorically
     equivalent to the apex of a preserved `RTop` limit cone over a diagram of space-slice topoi
     `𝒮_{/K_i}`, a pair-lifting lemma for preserved `RTop` limit cones produces a closed embedding
     `X ↪ ∏ i, π₀(K_i)` into a product of discrete spaces.
   - Combining this with `not_isClosedEmbedding_Iio_omega_one_discrete_product` shows that
     `Shv([0, ω₁))` is not categorically equivalent (in either direction) to any limit apex of
     `printedLocalSystemsDiagram F ψ`, for any `F : 𝒮 ⟶ 𝒮`, any classifier `ψ` of the Cartesian
     slice fibration `targetEval spaces.{u}`, and any preserved `RTop` limit cone `P`.

## Attribution

- The ordinal witness `[0, ω₁)` and the closed-embedding topological obstruction
  (`not_isClosedEmbedding_Iio_omega_one_discrete_product`) follow **Yonoha** in Hub `#4069`
  (`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4069#issuecomment-8024519043`
  and
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4069#issuecomment-8038101907`),
  mounted in `HigherToposTheory/Chapter7/HeytingPushforwardCounterexample.lean` by **ochachacha**
  (Hub `#4671`), together with **ochachacha**'s forward projection theorem in
  `HigherToposTheory/Chapter7/ToposShape/AlgebraicLocalSystemsProjection.lean` (Hub `#4744`).
- The native higher-topos proof architecture — Boolean gluing + geometric-image shortcut for
  algebraicity of `Γ`, the pair-lifting and invertibility-detection lemmas for preserved `RTop`
  limit cones via contractible components in representable left fibrations, and the direct
  point-topology extraction of the closed embedding `X ↪ ∏ i, π₀(K_i)` — follows **u9lyfish** in
  Hub `#4069`
  (`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4069#issuecomment-8130816845`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories
  (IsFinal IsInitial leftMappingSpace HasSimplicialHomotopyInverse
    exists_edge_of_homotopyCategory_hom cylinderMappingFiber
    cylinderMappingFiber_kanComplex leftMappingSpace_kanComplex
    componentSubcomplex componentSubcomplex_kanComplex componentSubcomplexMap
    hasSimplicialHomotopyInverse_componentSubcomplexMap
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber
    leftMappingSpaceToCylinderFiber cylinderMappingFiberVertexEquiv
    cylinderMappingFiberComponentsEquiv leftMappingSpaceHomEquiv
    pointSectionEvaluation sectionSpace sectionSpaceHomEquiv
    sectionSpaceRestriction)
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.ToposShape
open HigherToposTheory.CellLikeShapeEquivalence
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Algebraicity of `Γ : Shv(X) ⟶ 𝒮` for spaces with a clopen basis -/

section ClopenBasisAlgebraicity

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- The ordinal space `[0, ω₁)` with the order subspace topology from `Ordinal.{u}`. -/
abbrev OrdinalSpace : Type (u + 1) :=
  Set.Iio (Ordinal.omega.{u} 1)

/-- `[0, ω₁)` is `u`-small (its cardinality is `ℵ₁ : Cardinal.{u}`). -/
instance small_ordinalSpace : Small.{u} OrdinalSpace.{u} :=
  small_Iio (Ordinal.omega.{u} 1)

/-- Every open neighborhood in `[0, ω₁)` contains a clopen neighborhood. -/
theorem exists_isClopen_mem_le_ordinalSpace (W : Opens OrdinalSpace.{u}) (x : OrdinalSpace.{u})
    (hx : x ∈ W) :
    ∃ U : Opens OrdinalSpace.{u}, IsClopen (U : Set OrdinalSpace.{u}) ∧ x ∈ U ∧ U ≤ W := by
  have hIioOpen : IsOpen (Set.Iio (Ordinal.omega.{u} 1)) := isOpen_Iio
  have hImgOpen :
      IsOpen ((Subtype.val : OrdinalSpace.{u} → Ordinal.{u}) '' (W : Set OrdinalSpace.{u})) :=
    hIioOpen.isOpenMap_subtype_val _ W.isOpen
  have hMemNhds :
      (Subtype.val : OrdinalSpace.{u} → Ordinal.{u}) '' (W : Set OrdinalSpace.{u}) ∈ nhds x.1 :=
    hImgOpen.mem_nhds ⟨x, hx, rfl⟩
  by_cases hx0 : x.1 = 0
  · let U : Opens OrdinalSpace.{u} :=
      ⟨(Subtype.val : OrdinalSpace.{u} → Ordinal.{u}) ⁻¹' Set.Iic 0,
        SuccOrder.isOpen_Iic.preimage continuous_subtype_val⟩
    refine ⟨U, ⟨isClosed_Iic.preimage continuous_subtype_val, U.isOpen⟩, ?_, ?_⟩
    · change x.1 ≤ 0
      exact hx0.le
    · intro y hy
      have hy0 : y.1 = 0 := le_antisymm hy bot_le
      have hyx : y = x := Subtype.ext (hy0.trans hx0.symm)
      exact hyx ▸ hx
  · have hpos : (0 : Ordinal.{u}) < x.1 := bot_lt_iff_ne_bot.2 hx0
    obtain ⟨b, hbx, hbsub⟩ := exists_Ioc_subset_of_mem_nhds hMemNhds ⟨0, hpos⟩
    have hIocClopen : IsClopen (Set.Ioc b x.1) := by
      have hEq : Set.Ioc b x.1 = Set.Iic x.1 ∩ (Set.Iic b)ᶜ := by
        ext z
        simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Iic, Set.mem_compl_iff, not_le]
        exact and_comm
      rw [hEq]
      exact ⟨isClosed_Iic.inter SuccOrder.isOpen_Iic.isClosed_compl,
        SuccOrder.isOpen_Iic.inter isClosed_Iic.isOpen_compl⟩
    let U : Opens OrdinalSpace.{u} :=
      ⟨(Subtype.val : OrdinalSpace.{u} → Ordinal.{u}) ⁻¹' Set.Ioc b x.1,
        hIocClopen.isOpen.preimage continuous_subtype_val⟩
    refine ⟨U, ⟨hIocClopen.isClosed.preimage continuous_subtype_val, U.isOpen⟩, ?_, ?_⟩
    · exact ⟨hbx, le_rfl⟩
    · intro y hy
      obtain ⟨z, hzW, hzy⟩ := hbsub hy
      exact (Subtype.ext hzy.symm) ▸ hzW

/-- A final object of `Shv(X)` has final sections on every open subset. -/
private theorem isFinal_sheafValue_of_isFinal
    {t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t) (V : Opens X) :
    IsFinal spaces.{u} (sheafValue t V) := by
  have hFinalTop : IsFinal (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) (openSubterminal ⊤) :=
    isFinal_openSubterminal_top
  obtain ⟨e₁, h₁, h₀⟩ := hFinalTop.exists_hom t
  obtain ⟨e₂, h₁', h₀'⟩ := ht.exists_hom (openSubterminal ⊤)
  have hSubT : Subsingleton (HomotopyCategory.mk t ⟶ HomotopyCategory.mk t) := by
    have h : IsTruncatedObject (-1) t :=
      ((isTruncatedObject_neg_two_iff_isFinal t).2 ht).mono (show (-2 : ℤ) ≤ -1 by decide)
    have htr := (isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber (-1) t t).1 (h t)
    exact ((LeanFormalizations.Quasicategories.cylinderMappingFiberComponentsEquiv t t).symm.trans
      (realizationComponentEquiv _)).subsingleton_congr.mpr (htr.1 (by decide))
  have hSubTop : Subsingleton (HomotopyCategory.mk (openSubterminal (⊤ : Opens X)) ⟶
      HomotopyCategory.mk (openSubterminal (⊤ : Opens X))) := by
    have h : IsTruncatedObject (-1) (openSubterminal (⊤ : Opens X)) :=
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hFinalTop).mono (show (-2 : ℤ) ≤ -1 by decide)
    have htr := (isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber (-1)
      (openSubterminal (⊤ : Opens X)) (openSubterminal ⊤)).1 (h _)
    exact ((LeanFormalizations.Quasicategories.cylinderMappingFiberComponentsEquiv _ _).symm.trans
      (realizationComponentEquiv _)).subsingleton_congr.mpr (htr.1 (by decide))
  have hIso : HomotopyCategory.mk t ≅ HomotopyCategory.mk (openSubterminal ⊤) :=
    { hom := homMk (Edge.mk e₁ h₁ h₀)
      inv := homMk (Edge.mk e₂ h₁' h₀')
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }
  have hEv (H : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
      (sheafEvaluation spaces.{u} V).app (op ⦋0⦌) H = sheafValue H V := by
    refine Eq.trans ?_ (evalAtVertex_functionSpaceVertexEquiv (sheafDiagram H) (posetOpVertex V))
    rw [sheafDiagram, Equiv.apply_symm_apply]
    rfl
  have hValIso : HomotopyCategory.mk (sheafValue t V) ≅
      HomotopyCategory.mk (sheafValue (openSubterminal ⊤) V) :=
    eqToIso (congrArg HomotopyCategory.mk (hEv t).symm) ≪≫
      (mapHomotopyCategory (sheafEvaluation spaces.{u} V)).mapIso hIso ≪≫
      eqToIso (congrArg HomotopyCategory.mk (hEv (openSubterminal ⊤)))
  exact (isTruncatedObject_neg_two_iff_isFinal _).1
    ((isTruncatedObject_iff_of_iso hValIso (-2)).2
      ((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_sheafValue_openSubterminal le_top)))

/-- Every open subset on which an initial sheaf has a section is empty. -/
private theorem eq_bot_of_isInitial_sheafSections
    {i : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (hi : IsInitial _ i)
    {W : Opens X} (hW : Nonempty ((sheafSections i W) _⦋0⦌)) : W = ⊥ := by
  obtain ⟨e, h₁, h₀⟩ := hi.exists_hom (openSubterminal (⊥ : Opens X))
  have hbot := nonempty_sheafSections_of_edge (Edge.mk e h₁ h₀) W hW
  exact le_bot_iff.1 (nonempty_sheafSections_openSubterminal_iff.1 hbot)

/-- Mapping a square with prescribed sides along a functor preserves the sides. -/
private theorem isSquareWithSides_comp {C D : SSet.{u + 1}}
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C} {x a b c : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) (F : C ⟶ D) :
    IsSquareWithSides (s ≫ F) (xa.map F) (xb.map F) (ac.map F) (bc.map F) where
  left := by rw [← Category.assoc, ← h.left]; exact (SSet.yonedaEquiv_symm_comp _ _).symm
  top := by rw [← Category.assoc, ← h.top]; exact (SSet.yonedaEquiv_symm_comp _ _).symm
  bottom := by rw [← Category.assoc, ← h.bottom]; exact (SSet.yonedaEquiv_symm_comp _ _).symm
  right := by rw [← Category.assoc, ← h.right]; exact (SSet.yonedaEquiv_symm_comp _ _).symm

/-- The four corner vertices of a square with prescribed sides. -/
private theorem isSquareWithSides_corners {C : SSet.{u + 1}}
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C} {x a b c : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) :
    s.app (op ⦋0⦌) (squareShapeVertex 0 0) = x ∧
    s.app (op ⦋0⦌) (squareShapeVertex 1 0) = a ∧
    s.app (op ⦋0⦌) (squareShapeVertex 0 1) = b ∧
    s.app (op ⦋0⦌) (squareShapeVertex 1 1) = c := by
  have eval0 {v w : C _⦋0⦌} (e : Edge v w) :
      (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v := by
    have h1 := e.δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const] at h1
    have h1' := ConcreteCategory.congr_hom (congr_app h1 (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
    rw [NatTrans.comp_app, types_comp_apply] at h1'
    simpa [SSet.const_app, SSet.yonedaEquiv_symm_zero, SimplexCategory.const_eq_id] using h1'
  have eval1 {v w : C _⦋0⦌} (e : Edge v w) :
      (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = w := by
    have h0 := e.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const] at h0
    have h0' := ConcreteCategory.congr_hom (congr_app h0 (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
    rw [NatTrans.comp_app, types_comp_apply] at h0'
    simpa [SSet.const_app, SSet.yonedaEquiv_symm_zero, SimplexCategory.const_eq_id] using h0'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hL := ConcreteCategory.congr_hom (congr_app h.left (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
    exact hL.symm.trans (eval0 xa)
  · have hL := ConcreteCategory.congr_hom (congr_app h.left (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)
    exact hL.symm.trans (eval1 xa)
  · have hT := ConcreteCategory.congr_hom (congr_app h.top (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)
    exact hT.symm.trans (eval1 xb)
  · have hR := ConcreteCategory.congr_hom (congr_app h.right (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)
    exact hR.symm.trans (eval1 bc)

/-- The sides of `posetSquare hu hv htu htv` in `nerve Pᵒᵖ`. -/
private theorem isSquareWithSides_posetSquare {P : Type (u + 1)} [PartialOrder P]
    {w u v t : P} (hu : u ≤ w) (hv : v ≤ w) (htu : t ≤ u) (htv : t ≤ v) :
    IsSquareWithSides (posetSquare hu hv htu htv)
      (nerve.edgeMk (homOfLE hu).op)
      (nerve.edgeMk (homOfLE hv).op)
      (nerve.edgeMk (homOfLE htu).op)
      (nerve.edgeMk (homOfLE htv).op) := by
  have hSide : ∀ (a b : P) (hab : b ≤ a) (f : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] ⊗ Δ[1])),
      ((f ≫ posetSquare hu hv htu htv).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0 = op a →
      ((f ≫ posetSquare hu hv htu htv).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).obj 0 = op b →
      SSet.yonedaEquiv.symm (nerve.edgeMk (homOfLE hab).op).edge =
        f ≫ posetSquare hu hv htu htv := by
    intro a b hab f h0 h1
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    have h0' : (SSet.yonedaEquiv (f ≫ posetSquare hu hv htu htv)).obj 0 = op a := by
      have hδ := congrArg (fun g : (nerve Pᵒᵖ) _⦋0⦌ ↦ g.obj 0)
        (SSet.stdSimplex.yonedaEquiv_δ_comp (f ≫ posetSquare hu hv htu htv) (1 : Fin 2))
      rw [stdSimplex.δ_one_eq_const] at hδ
      exact hδ.symm.trans h0
    have h1' : (SSet.yonedaEquiv (f ≫ posetSquare hu hv htu htv)).obj 1 = op b := by
      have hδ := congrArg (fun g : (nerve Pᵒᵖ) _⦋0⦌ ↦ g.obj 0)
        (SSet.stdSimplex.yonedaEquiv_δ_comp (f ≫ posetSquare hu hv htu htv) (0 : Fin 2))
      rw [stdSimplex.δ_zero_eq_const] at hδ
      exact hδ.symm.trans h1
    exact ComposableArrows.ext₁ h0'.symm h1'.symm (by
      have : ∀ {x y : Pᵒᵖ} (p q : x ⟶ y), p = q := fun p q ↦ Subsingleton.elim p q
      exact this _ _)
  refine ⟨hSide w u hu _ rfl rfl, hSide w v hv _ rfl rfl,
    hSide u t htu _ rfl rfl, hSide v t htv _ rfl rfl⟩

/-- In `spaces.{u}`, the pullback square of the two distinct points of `discreteKan (ULift Bool)`
has initial upper-left corner. -/
private theorem exists_pullbackSquare_boolPoints :
    ∃ (I : spaces.{u} _⦋0⦌) (p₀ p₁ : Edge I (spaces.ofKan onePointSpace.{u}))
      (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u}),
      IsPullbackSquare s ∧
      IsSquareWithSides s p₀ p₁
        (spacesEdge (discreteKanPoint (⟨false⟩ : ULift.{u} Bool)))
        (spacesEdge (discreteKanPoint (⟨true⟩ : ULift.{u} Bool))) ∧
      IsInitial spaces.{u} I := by
  let pt0 := spacesEdge (discreteKanPoint (⟨false⟩ : ULift.{u} Bool))
  let pt1 := spacesEdge (discreteKanPoint (⟨true⟩ : ULift.{u} Bool))
  obtain ⟨I, p₀, p₁, s, hs, hsq⟩ :=
    exists_isPullbackSquare_isSquareWithSides
      isInfinityTopos_spaces.{u}.isCartesianFibration_arrowTarget pt0 pt1
  refine ⟨I, p₀, p₁, s, hs, hsq, ?_⟩
  have hEmpty : IsEmpty ((spaces.vertexEquiv I).obj _⦋0⦌) := by
    refine ⟨fun v ↦ ?_⟩
    have hcomm := hsq.homMk_comp_eq
    have hπ := congrArg (fun φ ↦ spacesπ₀.map φ (π₀.mk v)) hcomm
    simp only [CategoryTheory.Functor.map_comp, types_comp_apply, spacesπ₀_map_homMk] at hπ
    have hpt : ∀ (b : ULift.{u} Bool)
        (x : π₀ (spaces.vertexEquiv (spaces.ofKan onePointSpace.{u})).obj),
        mapπ₀ (spacesHom (spacesEdge (discreteKanPoint b))).hom x =
          cast (congrArg (fun z : KanCat.{u} ↦ π₀ z.obj)
            (spaces.vertexEquiv_ofKan (discreteKan (ULift.{u} Bool))).symm)
            (π₀.mk (X := (discreteKan (ULift.{u} Bool)).obj) b) := by
      intro b x
      obtain ⟨a, rfl⟩ := π₀.mk_surjective x
      let fHom : onePointSpace.{u} ⟶ discreteKan (ULift.{u} Bool) :=
        ObjectProperty.homMk (discreteKanPoint b)
      have hHom : spacesHom (spacesEdge (discreteKanPoint b)) =
          spacesHom (spacesEdgeOfHom fHom) :=
        congrArg spacesHom (spacesEdge_eq_spacesEdgeOfHom (discreteKanPoint b))
      rw [hHom, spacesHom_spacesEdgeOfHom]
      have hcast : ∀ (K L : KanCat.{u}) (hK : K = onePointSpace.{u})
          (hL : L = discreteKan (ULift.{u} Bool)) (a' : K.obj _⦋0⦌),
          mapπ₀ (eqToHom hK ≫ fHom ≫ eqToHom hL.symm).hom (π₀.mk a') =
            cast (congrArg (fun z : KanCat.{u} ↦ π₀ z.obj) hL.symm)
              (π₀.mk (X := (discreteKan (ULift.{u} Bool)).obj) b) := by
        rintro K L rfl rfl a'
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        change mapπ₀ (discreteKanPoint b) (π₀.mk a') = _
        rw [mapπ₀_mk]
        rfl
      exact hcast _ _ (spaces.vertexEquiv_ofKan onePointSpace.{u})
        (spaces.vertexEquiv_ofKan (discreteKan (ULift.{u} Bool))) a
    rw [hpt ⟨false⟩ _, hpt ⟨true⟩ _] at hπ
    have hπ' : (π₀.mk (X := (discreteKan (ULift.{u} Bool)).obj) ⟨false⟩) =
        π₀.mk (X := (discreteKan (ULift.{u} Bool)).obj) ⟨true⟩ := by
      have hcast_eq : ∀ {α β : Type u} (h : α = β) {x y : α}, cast h x = cast h y → x = y := by
        rintro α _ rfl _ _ hxy; exact hxy
      exact hcast_eq _ hπ
    let eval : π₀ (discreteKan (ULift.{u} Bool)).obj → Bool :=
      π₀.lift (fun x ↦ x.down) (fun _ _ e ↦ congrArg ULift.down (e.src_eq.symm.trans e.tgt_eq))
    exact Bool.noConfusion (congrArg eval hπ')
  rw [← spaces.ofKan_vertexEquiv I]
  refine spaces_initial_of_empty _ (Limits.IsInitial.ofUniqueHom (fun _ ↦
    { app := fun n ↦ TypeCat.ofHom fun a ↦
        (hEmpty.false ((spaces.vertexEquiv I).obj.map (SimplexCategory.const ⦋0⦌ n.unop 0).op a)).elim
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun a ↦
        (hEmpty.false ((spaces.vertexEquiv I).obj.map (SimplexCategory.const ⦋0⦌ _ 0).op a)).elim })
    fun _ _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun a ↦
      (hEmpty.false ((spaces.vertexEquiv I).obj.map (SimplexCategory.const ⦋0⦌ _ 0).op a)).elim)

/-- A left adjoint between quasicategories preserves initial objects. -/
private theorem isInitial_map_of_isLeftAdjoint {C D : SSet.{u + 1}} [C.Quasicategory]
    [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint L R)
    {i : C _⦋0⦌} (hi : IsInitial C i) : IsInitial D (L.app (op ⦋0⦌) i) := by
  let q : simplicialRightCone (⊥_ SSet.{u + 1}) ⟶ C := SSet.const i
  have hq : IsColimitDiagram q :=
    (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u + 1})) q).2 (by
      change IsInitial C (SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ SSet.const i))
      rw [SSet.comp_const, SSet.yonedaEquiv_const]
      exact hi)
  have hqL : IsColimitDiagram (q ≫ L) := hAdj.isColimitDiagram_comp q hq
  have hInit := (isColimitDiagram_iff_isInitial_of_isInitial
    (initialIsInitial (C := SSet.{u + 1})) (q ≫ L)).1 hqL
  change IsInitial D (SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ SSet.const i ≫ L)) at hInit
  rw [SSet.const_comp, SSet.comp_const, SSet.yonedaEquiv_const] at hInit
  exact hInit

/-- Helper for transporting `sheafSectionsRestriction` along an equality of opens. -/
private theorem transport_sheafSectionsRestriction
    {F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {W₁ W₂ U : Opens X} (hEq : W₁ = W₂) (h₁ : U ≤ W₁) (h₂ : U ≤ W₂)
    (m : π₀ (sheafSections F W₁)) :
    mapπ₀ (sheafSectionsRestriction F h₂)
        (cast (congrArg (fun W ↦ π₀ (sheafSections F W)) hEq) m) =
      mapπ₀ (sheafSectionsRestriction F h₁) m := by
  subst hEq
  rfl

/-- Given a sheaf `B` and a component `mTop ∈ π₀(B(⊤))`, the adjunction
`constantSheafFunctor X ⊣ sheafGlobalSections X spaces` produces an edge `χ : T ⟶ B`
from `T = constantSheafFunctor X (*)` whose action on `π₀(T(⊤)) ⟶ π₀(B(⊤))` is `mTop`. -/
private theorem exists_edge_from_constant_onePoint [Small.{u} X]
    (B : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (mTop : π₀ (sheafSections B ⊤)) :
    let T := (constantSheafFunctor X).app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})
    ∃ χ : Edge T B, ∀ t : π₀ (sheafSections T ⊤), mapπ₀ (sheafSectionsMap χ ⊤) t = mTop := by
  intro T
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace X).quasicategory
  have hT_final : IsFinal (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) T :=
    (isLeftExact_constantSheafFunctor X).isFinal_image isFinal_onePointSpace
  obtain ⟨mPt, hmPt⟩ := π₀.mk_surjective mTop
  obtain ⟨em, hem⟩ := exists_edge_onePointSpace (sheafValue B ⊤) mPt
  obtain ⟨adj⟩ := (constantSheafFunctor_isLeftAdjoint X).nonempty_adjunction
  have hGlobB : (sheafGlobalSections X spaces.{u}).app (op ⦋0⦌) B = sheafValue B ⊤ :=
    sheafGlobalSections_app_vertex B
  have hGlobT : (sheafGlobalSections X spaces.{u}).app (op ⦋0⦌) T = sheafValue T ⊤ :=
    sheafGlobalSections_app_vertex T
  let mHom : HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶
      (mapHomotopyCategory (sheafGlobalSections X spaces.{u})).obj (HomotopyCategory.mk B) :=
    homMk em ≫ eqToHom (congrArg HomotopyCategory.mk hGlobB.symm)
  obtain ⟨χRaw, hχRaw_hom⟩ := exists_edge_of_homotopyCategory_hom
    ((adj.homEquiv (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}))
      (HomotopyCategory.mk B)).symm mHom)
  let χ : Edge T B := χRaw.ofEq rfl rfl
  refine ⟨χ, fun t ↦ ?_⟩
  have hAdjEq : adj.homEquiv (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}))
      (HomotopyCategory.mk B) (homMk χ) = mHom := by
    exact (congrArg (adj.homEquiv _ _) hχRaw_hom).trans (Equiv.apply_symm_apply _ _)
  rw [Adjunction.homEquiv_unit] at hAdjEq
  let eGlob : Edge ((sheafGlobalSections X spaces.{u}).app (op ⦋0⦌) T)
      ((sheafGlobalSections X spaces.{u}).app (op ⦋0⦌) B) :=
    χ.map (sheafGlobalSections X spaces.{u})
  have hMapEq : (mapHomotopyCategory (sheafGlobalSections X spaces.{u})).map (homMk χ) =
      eqToHom (congrArg HomotopyCategory.mk hGlobT) ≫ homMk (sheafValueMap χ ⊤) ≫
        eqToHom (congrArg HomotopyCategory.mk hGlobB.symm) := by
    have hKey : ∀ {x₁ x₂ y₁ y₂ : spaces.{u} _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
        (e₁ : Edge x₁ y₁) (e₂ : Edge x₂ y₂), e₁.edge = e₂.edge →
        homMk e₁ = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e₂ ≫
          eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
      rintro x₁ _ y₁ _ rfl rfl e₁ e₂ he
      obtain rfl := Edge.ext he
      simp
    exact hKey hGlobT hGlobB eGlob (sheafValueMap χ ⊤) rfl
  obtain ⟨pt1⟩ := nonempty_vertex_of_isFinal_spaces isFinal_onePointSpace.{u}
  have hπ := congrArg (fun φ ↦ spacesπ₀.map (φ ≫ eqToHom (congrArg HomotopyCategory.mk hGlobB))
    (π₀.mk pt1)) hAdjEq
  rw [hMapEq] at hπ
  simp only [mHom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    CategoryTheory.Functor.map_comp, types_comp_apply, spacesπ₀_map_homMk] at hπ
  have hSubT : Subsingleton (π₀ (sheafSections T ⊤)) :=
    subsingleton_π₀_of_isFinal_spaces (isFinal_sheafValue_of_isFinal hT_final ⊤)
  have hEqT : t = spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk hGlobT))
      (spacesπ₀.map (adj.unit.app (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u})))
        (π₀.mk pt1)) := hSubT.elim _ _
  have hSub1 : Subsingleton (π₀ (spaces.vertexEquiv (spaces.ofKan onePointSpace.{u})).obj) :=
    subsingleton_π₀_of_isFinal_spaces isFinal_onePointSpace.{u}
  have hpt1_eq : mapπ₀ (spacesHom em).hom (π₀.mk pt1) = π₀.mk mPt := by
    have h1 : π₀.mk pt1 = π₀.mk (X := (spaces.vertexEquiv (spaces.ofKan onePointSpace.{u})).obj)
        PUnit.unit := hSub1.elim _ _
    rw [h1, mapπ₀_mk, hem]
  exact (congrArg (mapπ₀ (sheafSectionsMap χ ⊤)) hEqT).trans (hπ.trans (hpt1_eq.trans hmPt))

/-- Commutativity of a square of sheaves on `π₀` of sections over an open subset `V`. -/
private theorem mapπ₀_sheafSectionsMap_square
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1})}
    {E A B D : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {xa : Edge E A} {xb : Edge E B} {ac : Edge A D} {bc : Edge B D}
    (hsq : IsSquareWithSides s xa xb ac bc) (V : Opens X) (a : π₀ (sheafSections E V)) :
    mapπ₀ (sheafSectionsMap ac V) (mapπ₀ (sheafSectionsMap xa V) a) =
      mapπ₀ (sheafSectionsMap bc V) (mapπ₀ (sheafSectionsMap xb V) a) := by
  have hEv : ∀ H : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      (sheafEvaluation spaces.{u} V).app (op ⦋0⦌) H = sheafValue H V := fun H ↦ by
    refine Eq.trans ?_ (evalAtVertex_functionSpaceVertexEquiv (sheafDiagram H) (posetOpVertex V))
    rw [sheafDiagram, Equiv.apply_symm_apply]
    rfl
  have hMap : ∀ {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (e : Edge F G),
      (mapHomotopyCategory (sheafEvaluation spaces.{u} V)).map (homMk e) =
        eqToHom (congrArg HomotopyCategory.mk (hEv F)) ≫ homMk (sheafValueMap e V) ≫
          eqToHom (congrArg HomotopyCategory.mk (hEv G).symm) := fun e ↦ by
    have hKey : ∀ {x₁ x₂ y₁ y₂ : spaces.{u} _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
        (e₁ : Edge x₁ y₁) (e₂ : Edge x₂ y₂), e₁.edge = e₂.edge →
        homMk e₁ = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e₂ ≫
          eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
      rintro x₁ _ y₁ _ rfl rfl e₁ e₂ he
      obtain rfl := Edge.ext he
      simp
    exact hKey (hEv _) (hEv _) (e.map (sheafEvaluation spaces.{u} V)) (sheafValueMap e V) rfl
  have hEq := congrArg (mapHomotopyCategory (sheafEvaluation spaces.{u} V)).map hsq.homMk_comp_eq
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    hMap xa, hMap ac, hMap xb, hMap bc] at hEq
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hEq
  have hEq' : homMk (sheafValueMap xa V) ≫ homMk (sheafValueMap ac V) =
      homMk (sheafValueMap xb V) ≫ homMk (sheafValueMap bc V) := by
    have h1 := congrArg (fun φ ↦ eqToHom (congrArg HomotopyCategory.mk (hEv E).symm) ≫ φ ≫
      eqToHom (congrArg HomotopyCategory.mk (hEv D))) hEq
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using h1
  have hπ := congrArg (fun φ : HomotopyCategory.mk (sheafValue E V) ⟶
      HomotopyCategory.mk (sheafValue D V) ↦ spacesπ₀.map φ a) hEq'
  simpa only [CategoryTheory.Functor.map_comp, types_comp_apply, spacesπ₀_map_homMk] using hπ

/-- Helper for `imageObjects_openSubterminal_of_isClopen` with `T` and `B` abstracted so the
elaborator does not unfold `constantSheafFunctor X`. -/
private theorem imageObjects_openSubterminal_of_isClopen_aux [Small.{u} X]
    (U : Opens X) (hU : IsClopen (U : Set X))
    (T B : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (i₀ i₁ : Edge T B)
    (hT_final : IsFinal (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) T)
    (hT_mem : (sheafGlobalSectionsGeometricMorphism X).imageObjects (HomotopyCategory.mk T))
    (hB_mem : (sheafGlobalSectionsGeometricMorphism X).imageObjects (HomotopyCategory.mk B))
    (hi₀_mono : IsMonomorphism i₀)
    (hChi : ∀ mTop : π₀ (sheafSections B ⊤),
      ∃ χ : Edge T B, ∀ t : π₀ (sheafSections T ⊤), mapπ₀ (sheafSectionsMap χ ⊤) t = mTop)
    (hDisjoint : ∃ (I : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
      (q₀ q₁ : Edge I T) (sI : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1})),
      IsPullbackSquare sI ∧ IsSquareWithSides sI q₀ q₁ i₀ i₁ ∧
      IsInitial (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) I) :
    (sheafGlobalSectionsGeometricMorphism X).imageObjects
      (HomotopyCategory.mk (openSubterminal U)) := by
  let Γ := sheafGlobalSectionsGeometricMorphism X
  let hShv := isInfinityTopos_sheavesOfSpace X
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory := hShv.quasicategory
  let V : Opens X := ⟨(U : Set X)ᶜ, hU.isClosed.isOpen_compl⟩
  have hUV_sup : U ⊔ V = ⊤ := by
    ext x
    change x ∈ (U : Set X) ∨ x ∉ (U : Set X) ↔ True
    simp [em]
  have hUV_inf : U ⊓ V = ⊥ := by
    ext x
    change (x ∈ (U : Set X) ∧ x ∉ (U : Set X)) ↔ False
    simp
  -- Step 1: Glue `i₀` on `U` and `i₁` on `V` to a global section `mTop ∈ π₀(B(⊤))`.
  let S : Set (Opens X) := {W | W ≤ U ∨ W ≤ V}
  have hcov : IsCoveringSieve (U ⊔ V) S := by
    refine ⟨fun W₁ W₂ hle h ↦ h.imp hle.trans hle.trans,
      fun W h ↦ h.elim (fun h ↦ h.trans le_sup_left) fun h ↦ h.trans le_sup_right, fun p hp ↦ ?_⟩
    exact Set.mem_iUnion₂.2 (hp.elim (fun h ↦ ⟨U, .inl le_rfl, h⟩) fun h ↦ ⟨V, .inr le_rfl, h⟩)
  have hMV : IsPullbackSquare
      (posetSquare (le_sup_left : U ≤ U ⊔ V) le_sup_right inf_le_left inf_le_right ≫
        sheafDiagram B) :=
    (isLimitDiagram_posetCone_union_iff_isPullbackSquare (· ∈ S) (sheafDiagram B)
      (le_sup_left : U ≤ U ⊔ V) le_sup_right inf_le_left inf_le_right
      (fun _ h₁ h₂ ↦ le_inf h₁ h₂) fun _ _ ↦ Iff.rfl).1
      (isSheaf_sheafDiagram B (U ⊔ V) S hcov)
  have hMV_sides := isSquareWithSides_comp
    (isSquareWithSides_posetSquare (le_sup_left : U ≤ U ⊔ V) le_sup_right inf_le_left inf_le_right)
    (sheafDiagram B)
  let tU : π₀ (sheafSections T U) :=
    π₀.mk (Classical.choice (nonempty_sheafSections_of_isFinal hT_final U))
  let tV : π₀ (sheafSections T V) :=
    π₀.mk (Classical.choice (nonempty_sheafSections_of_isFinal hT_final V))
  have hBotFinal : IsFinal spaces.{u} (sheafValue B (U ⊓ V)) := by
    rw [hUV_inf]
    exact (isSheaf_sheafDiagram B).isFinal_bot
  have hBotSub : Subsingleton (π₀ (sheafSections B (U ⊓ V))) :=
    subsingleton_π₀_of_isFinal_spaces hBotFinal
  obtain ⟨mUV, hmU, hmV⟩ := hMV.exists_π₀_spaces
    hMV_sides.left hMV_sides.top hMV_sides.bottom hMV_sides.right
    (mapπ₀ (sheafSectionsMap i₀ U) tU)
    (mapπ₀ (sheafSectionsMap i₁ V) tV)
    (hBotSub.elim _ _)
  let mTop : π₀ (sheafSections B ⊤) :=
    cast (congrArg (fun W ↦ π₀ (sheafSections B W)) hUV_sup) mUV
  have hmTopU : mapπ₀ (sheafSectionsRestriction B (le_top : U ≤ ⊤)) mTop =
      mapπ₀ (sheafSectionsMap i₀ U) tU :=
    (transport_sheafSectionsRestriction hUV_sup le_sup_left le_top mUV).trans hmU
  have hmTopV : mapπ₀ (sheafSectionsRestriction B (le_top : V ≤ ⊤)) mTop =
      mapπ₀ (sheafSectionsMap i₁ V) tV :=
    (transport_sheafSectionsRestriction hUV_sup le_sup_right le_top mUV).trans hmV
  -- Step 2: Realize `mTop` as a morphism `χ : Edge T B`.
  obtain ⟨χ, hχ_top⟩ := hChi mTop
  have hχ_rest : ∀ (W : Opens X) (t : π₀ (sheafSections T W)),
      mapπ₀ (sheafSectionsMap χ W) t =
        mapπ₀ (sheafSectionsRestriction B (le_top : W ≤ ⊤)) mTop := by
    intro W t
    obtain ⟨tTop⟩ := nonempty_sheafSections_of_isFinal hT_final ⊤
    have hSubW := subsingleton_π₀_of_isFinal_spaces (isFinal_sheafValue_of_isFinal hT_final W)
    have ht : t = mapπ₀ (sheafSectionsRestriction T (le_top : W ≤ ⊤)) (π₀.mk tTop) :=
      hSubW.elim _ _
    have h1 := mapπ₀_sheafSectionsMap_restriction χ (le_top : W ≤ ⊤) (π₀.mk tTop)
    rw [hχ_top (π₀.mk tTop)] at h1
    exact (congrArg (mapπ₀ (sheafSectionsMap χ W)) ht).trans h1
  have hχ_U : ∀ t : π₀ (sheafSections T U),
      mapπ₀ (sheafSectionsMap χ U) t = mapπ₀ (sheafSectionsMap i₀ U) t := by
    intro t
    have hSubU := subsingleton_π₀_of_isFinal_spaces (isFinal_sheafValue_of_isFinal hT_final U)
    rw [hχ_rest U t, hmTopU, hSubU.elim tU t]
  have hχ_V : ∀ t : π₀ (sheafSections T V),
      mapπ₀ (sheafSectionsMap χ V) t = mapπ₀ (sheafSectionsMap i₁ V) t := by
    intro t
    have hSubV := subsingleton_π₀_of_isFinal_spaces (isFinal_sheafValue_of_isFinal hT_final V)
    rw [hχ_rest V t, hmTopV, hSubV.elim tV t]
  -- Step 3: Form the pullback `P := T ×_B T` of `i₀` along `χ`.
  obtain ⟨P, p₀, p₁, sP, hsP, hsqP⟩ :=
    exists_isPullbackSquare_isSquareWithSides hShv.isCartesianFibration_arrowTarget χ i₀
  have hP_mem : Γ.imageObjects (HomotopyCategory.mk P) := by
    obtain ⟨h00, h10, h01, h11⟩ := isSquareWithSides_corners hsqP
    have h := Γ.isStableUnderFiniteLimits_imageObjects.prop_of_isPullbackSquare hsP
      (h10.symm ▸ hT_mem) (h01.symm ▸ hT_mem) (h11.symm ▸ hB_mem)
    exact h00 ▸ h
  -- Step 4: `P` is subterminal since `i₀` is a monomorphism.
  have hp₀_mono : IsMonomorphism p₀ :=
    isTruncatedMorphism_left_of_isPullbackSquare hsP hsqP hi₀_mono
  have hP_sub : IsTruncatedObject (-1) P :=
    (isTruncatedObject_source_iff_isTruncatedMorphism
      (((isTruncatedObject_neg_two_iff_isFinal T).2 hT_final).mono (show (-2 : ℤ) ≤ -1 by decide))
      p₀).2 hp₀_mono
  -- Step 5: `sectionSupport P = U`, so `openSubterminal U ≅ P`.
  have hSupport : SpaceSheafSubterminalOpens.sectionSupport P = U := by
    apply le_antisymm
    · let W : Opens X := SpaceSheafSubterminalOpens.sectionSupport P
      have hW : Nonempty ((sheafSections P W) _⦋0⦌) :=
        (SpaceSheafSubterminalOpens.nonempty_sheafSections_iff_le_support hP_sub W).2 le_rfl
      have hWV_nonempty : Nonempty ((sheafSections P (W ⊓ V)) _⦋0⦌) :=
        nonempty_sheafSections_mono P inf_le_left hW
      obtain ⟨a⟩ := hWV_nonempty
      have hCommW : mapπ₀ (sheafSectionsMap χ (W ⊓ V))
            (mapπ₀ (sheafSectionsMap p₀ (W ⊓ V)) (π₀.mk a)) =
          mapπ₀ (sheafSectionsMap i₀ (W ⊓ V))
            (mapπ₀ (sheafSectionsMap p₁ (W ⊓ V)) (π₀.mk a)) :=
        mapπ₀_sheafSectionsMap_square hsqP (W ⊓ V) (π₀.mk a)
      have hSubWV := subsingleton_π₀_of_isFinal_spaces (isFinal_sheafValue_of_isFinal hT_final (W ⊓ V))
      let tWV : π₀ (sheafSections T (W ⊓ V)) := mapπ₀ (sheafSectionsMap p₀ (W ⊓ V)) (π₀.mk a)
      have hEq1 : mapπ₀ (sheafSectionsMap p₁ (W ⊓ V)) (π₀.mk a) = tWV := hSubWV.elim _ _
      rw [hEq1] at hCommW
      have hχ_WV : mapπ₀ (sheafSectionsMap χ (W ⊓ V)) tWV =
          mapπ₀ (sheafSectionsMap i₁ (W ⊓ V)) tWV := by
        have htWV : tWV = mapπ₀ (sheafSectionsRestriction T (inf_le_right : W ⊓ V ≤ V)) tV :=
          hSubWV.elim _ _
        rw [htWV, mapπ₀_sheafSectionsMap_restriction χ (inf_le_right : W ⊓ V ≤ V) tV,
          hχ_V tV, ← mapπ₀_sheafSectionsMap_restriction i₁ (inf_le_right : W ⊓ V ≤ V) tV]
      rw [hχ_WV] at hCommW
      obtain ⟨I, q₀, q₁, sI, hsI, hsqI, hI_init⟩ := hDisjoint
      obtain ⟨mI, -, -⟩ := hsI.exists_π₀_sheafSections
        hsqI.left hsqI.top hsqI.bottom hsqI.right (V := W ⊓ V) tWV tWV hCommW.symm
      obtain ⟨ptI, -⟩ := π₀.mk_surjective mI
      have hWV_bot : W ⊓ V = ⊥ := eq_bot_of_isInitial_sheafSections hI_init ⟨ptI⟩
      intro x hxW
      by_contra hxU
      have hxWV : x ∈ (W ⊓ V : Opens X) := ⟨hxW, hxU⟩
      rw [hWV_bot] at hxWV
      exact hxWV
    · obtain ⟨mU, -, -⟩ := hsP.exists_π₀_sheafSections
        hsqP.left hsqP.top hsqP.bottom hsqP.right (V := U) tU tU (hχ_U tU)
      obtain ⟨ptU, -⟩ := π₀.mk_surjective mU
      exact (SpaceSheafSubterminalOpens.nonempty_sheafSections_iff_le_support hP_sub U).1 ⟨ptU⟩
  obtain ⟨iso⟩ := SpaceSheafSubterminalOpens.nonempty_iso_openSubterminal hP_sub
  rw [hSupport] at iso
  exact Γ.imageObjects.prop_of_iso iso.symm hP_mem

private theorem isMonomorphism_of_edge_val_eq {C : SSet.{u + 1}}
    {inst₁ inst₂ : C.Quasicategory}
    {x₁ x₂ y₁ y₂ : C _⦋0⦌} {e₁ : Edge x₁ y₁} {e₂ : Edge x₂ y₂}
    (he : e₁.edge = e₂.edge) (h2 : @IsMonomorphism C inst₂ _ _ e₂) :
    @IsMonomorphism C inst₁ _ _ e₁ := by
  obtain rfl : inst₁ = inst₂ := Subsingleton.elim _ _
  have hx : x₁ = x₂ := e₁.src_eq.symm.trans (congrArg (C.δ 1) he |>.trans e₂.src_eq)
  have hy : y₁ = y₂ := e₁.tgt_eq.symm.trans (congrArg (C.δ 0) he |>.trans e₂.tgt_eq)
  subst hx hy
  obtain rfl := Edge.ext he
  exact h2

private theorem spacesEdge_edge_congr {X Y : SSet.{u}} {hX₁ hX₂ : X.KanComplex}
    {hY₁ hY₂ : Y.KanComplex} (f : X ⟶ Y) :
    (@spacesEdge X Y hX₁ hY₁ f).edge = (@spacesEdge X Y hX₂ hY₂ f).edge := by
  obtain rfl : hX₁ = hX₂ := Subsingleton.elim _ _
  obtain rfl : hY₁ = hY₂ := Subsingleton.elim _ _
  rfl

private def boolPtEdge (b : Bool) :
    Edge (spaces.ofKan onePointSpace.{u}) (spaces.ofKan (discreteKan (ULift.{u} Bool))) :=
  Edge.mk (spacesEdge (discreteKanPoint (⟨b⟩ : ULift.{u} Bool))).edge
    ((spacesEdge (discreteKanPoint (⟨b⟩ : ULift.{u} Bool))).src_eq.trans
      (congrArg spaces.ofKan (ObjectProperty.FullSubcategory.ext rfl)))
    ((spacesEdge (discreteKanPoint (⟨b⟩ : ULift.{u} Bool))).tgt_eq.trans
      (congrArg spaces.ofKan (ObjectProperty.FullSubcategory.ext rfl)))

private theorem isMonomorphism_boolPtEdge_false :
    IsMonomorphism (boolPtEdge.{u} false) := by
  have h := isMonomorphism_spacesEdge_discreteKanPoint (⟨false⟩ : ULift.{u} Bool)
  refine @isMonomorphism_of_edge_val_eq _ _ _ _ _ _ _ (boolPtEdge.{u} false) _ ?_ h
  exact spacesEdge_edge_congr (discreteKanPoint (⟨false⟩ : ULift.{u} Bool))

private theorem exists_pullbackSquare_constant_boolPoints [Small.{u} X] :
    ∃ (I : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
      (q₀ : Edge I ((constantSheafFunctor X).app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})))
      (q₁ : Edge I ((constantSheafFunctor X).app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})))
      (sI : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1})),
      IsPullbackSquare sI ∧
        IsSquareWithSides sI q₀ q₁
          ((boolPtEdge.{u} false).map (constantSheafFunctor X))
          ((boolPtEdge.{u} true).map (constantSheafFunctor X)) ∧
        IsInitial (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) I := by
  obtain ⟨I, q₀, q₁, sI, hsI, hsqI, hI_init⟩ := exists_pullbackSquare_boolPoints.{u}
  have hFin : SSet.Finite (Λ[2, 2] : SSet.{u + 1}) := inferInstance
  have hsqI' : IsSquareWithSides sI q₀ q₁ (boolPtEdge.{u} false) (boolPtEdge.{u} true) :=
    ⟨hsqI.left, hsqI.top, hsqI.bottom, hsqI.right⟩
  exact ⟨(constantSheafFunctor X).app (op ⦋0⦌) I,
    q₀.map (constantSheafFunctor X), q₁.map (constantSheafFunctor X), sI ≫ constantSheafFunctor X,
    (DisjointCoproductPullback.isPullbackSquare_iff_isLimitDiagram_cospan
      (sI ≫ constantSheafFunctor X)).2 (by
      rw [← Category.assoc]
      exact (isLeftExact_constantSheafFunctor X).isLimitDiagram_postcomp hFin
        ((DisjointCoproductPullback.isPullbackSquare_iff_isLimitDiagram_cospan sI).1 hsI)),
    isSquareWithSides_comp hsqI' (constantSheafFunctor X),
    isInitial_map_of_isLeftAdjoint (constantSheafFunctor_isLeftAdjoint X) hI_init⟩

private theorem isMonomorphism_constantSheaf_map [Small.{u} X]
    {a b : spaces.{u} _⦋0⦌} (f : Edge a b) (hf : IsMonomorphism f) :
    IsMonomorphism (f.map (constantSheafFunctor X)) :=
  (isLeftExact_constantSheafFunctor X).isTruncatedMorphism_map
    (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      isInfinityTopos_spaces.{u}.admitsFiniteColimits_op)
    (-1) f hf

private theorem isFinal_constant_onePoint [Small.{u} X] :
    IsFinal (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
      ((constantSheafFunctor X).app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})) :=
  (isLeftExact_constantSheafFunctor X).isFinal_image isFinal_onePointSpace

private theorem imageObjects_constantSheaf [Small.{u} X] (y : spaces.{u} _⦋0⦌) :
    (sheafGlobalSectionsGeometricMorphism X).imageObjects
      (HomotopyCategory.mk ((constantSheafFunctor X).app (op ⦋0⦌) y)) := by
  have hEq : (sheafGlobalSectionsGeometricMorphism X).inverseImage.app (op ⦋0⦌) y =
      (constantSheafFunctor X).app (op ⦋0⦌) y :=
    congrArg (fun F ↦ F.app (op ⦋0⦌) y) (sheafGlobalSectionsGeometricMorphism_inverseImage X)
  rw [← hEq]
  exact (sheafGlobalSectionsGeometricMorphism X).imageObjects_inverseImage y

/-- For any clopen subset `U` of a small topological space `X`, the open subterminal sheaf
`openSubterminal U` lies in the geometric image of `Γ : Shv(X) ⟶ 𝒮`. -/
private theorem imageObjects_openSubterminal_of_isClopen [Small.{u} X]
    (U : Opens X) (hU : IsClopen (U : Set X)) :
    (sheafGlobalSectionsGeometricMorphism X).imageObjects
      (HomotopyCategory.mk (openSubterminal U)) :=
  imageObjects_openSubterminal_of_isClopen_aux U hU
    ((constantSheafFunctor X).app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u}))
    ((constantSheafFunctor X).app (op ⦋0⦌) (spaces.ofKan (discreteKan (ULift.{u} Bool))))
    ((boolPtEdge.{u} false).map (constantSheafFunctor X))
    ((boolPtEdge.{u} true).map (constantSheafFunctor X))
    isFinal_constant_onePoint
    (imageObjects_constantSheaf _)
    (imageObjects_constantSheaf _)
    (isMonomorphism_constantSheaf_map _ isMonomorphism_boolPtEdge_false)
    (exists_edge_from_constant_onePoint _)
    exists_pullbackSquare_constant_boolPoints

/-- **Algebraicity of `Γ : Shv(X) ⟶ 𝒮` for spaces with a clopen basis.**
Every small topological space `X` admitting a basis of clopen subsets has an algebraic
global-sections geometric morphism `Shv(X) ⟶ 𝒮` (and hence every geometric morphism
`Shv(X) ⟶ 𝒮` is algebraic). -/
theorem isAlgebraic_sheafGlobalSections_of_clopenBasis [Small.{u} X]
    (hBasis : ∀ (W : Opens X) (x : X), x ∈ W →
      ∃ U : Opens X, IsClopen (U : Set X) ∧ x ∈ U ∧ U ≤ W) :
    (sheafGlobalSectionsGeometricMorphism X).IsAlgebraic := by
  let Γ := sheafGlobalSectionsGeometricMorphism X
  let hShv := isInfinityTopos_sheavesOfSpace X
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory := hShv.quasicategory
  obtain ⟨g, -, hg_inv, -, -, -, -, -⟩ := Γ.exists_factorization
  let : (Γ.image : SSet.{u + 1}).Quasicategory := Γ.quasicategory_image
  obtain ⟨adj_g⟩ := g.adjunction.nonempty_adjunction
  have hOpenLe : ∀ {A B : Opens X},
      Nonempty (HomotopyCategory.mk (openSubterminal A) ⟶ HomotopyCategory.mk (openSubterminal B)) →
      A ≤ B := by
    rintro A B ⟨φ⟩
    obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom φ
    exact nonempty_sheafSections_openSubterminal_iff.1
      (nonempty_sheafSections_of_edge e A (nonempty_sheafSections_openSubterminal_iff.2 le_rfl))
  have hOpenMem : ∀ W : Opens X, Γ.imageObjects (HomotopyCategory.mk (openSubterminal W)) := by
    intro W
    have hgR_lex : IsLeftExact g.pushforward :=
      (isLeftExact_iff_preservesFiniteLimitDiagrams
        hShv.admitsFiniteColimits_op _).2 fun _ _ q hq ↦ g.adjunction.isLimitDiagram_comp q hq
    let iW : (Γ.image : SSet.{u + 1}) _⦋0⦌ := g.pushforward.app (op ⦋0⦌) (openSubterminal W)
    have hiW_sub : IsTruncatedObject (-1) iW :=
      hgR_lex.isTruncatedObject_map
        (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hShv.admitsFiniteColimits_op)
        (-1) (isTruncatedObject_openSubterminal W)
    let F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌ := g.inverseImage.app (op ⦋0⦌) iW
    have hF_sub : IsTruncatedObject (-1) F :=
      g.leftExact.isTruncatedObject_map
        (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 g.targetTopos.admitsFiniteColimits_op)
        (-1) hiW_sub
    have hF_mem : Γ.imageObjects (HomotopyCategory.mk F) := by
      have hEq : F = Γ.image.ι.app (op ⦋0⦌) iW := congrArg (fun φ ↦ φ.app (op ⦋0⦌) iW) hg_inv
      rw [hEq]
      exact (mem_fullSubcategory_obj_zero Γ.imageObjects _).1 iW.property
    let W' : Opens X := SpaceSheafSubterminalOpens.sectionSupport F
    obtain ⟨isoF⟩ := SpaceSheafSubterminalOpens.nonempty_iso_openSubterminal hF_sub
    have hW'_le : W' ≤ W := hOpenLe ⟨isoF.hom ≫ adj_g.counit.app (HomotopyCategory.mk (openSubterminal W))⟩
    have hW_le : W ≤ W' := by
      intro x hxW
      obtain ⟨U, hUclopen, hxU, hUW⟩ := hBasis W x hxW
      have hU_mem : Γ.imageObjects (HomotopyCategory.mk (openSubterminal U)) :=
        imageObjects_openSubterminal_of_isClopen U hUclopen
      let U₀ : (Γ.image : SSet.{u + 1}) _⦋0⦌ :=
        ⟨openSubterminal U, (mem_fullSubcategory_obj_zero Γ.imageObjects _).2 hU_mem⟩
      have hU_eq : g.inverseImage.app (op ⦋0⦌) U₀ = openSubterminal U :=
        congrArg (fun φ ↦ φ.app (op ⦋0⦌) U₀) hg_inv
      obtain ⟨eUW⟩ := nonempty_edge_openSubterminal (X := X) (U := U) (F := openSubterminal W)
        fun _ hV ↦ isFinal_sheafValue_openSubterminal (hV.trans hUW)
      let f₀ : (mapHomotopyCategory g.inverseImage).obj (HomotopyCategory.mk U₀) ⟶
          HomotopyCategory.mk (openSubterminal W) :=
        eqToHom (congrArg HomotopyCategory.mk hU_eq) ≫ homMk eUW
      let f₁ : HomotopyCategory.mk U₀ ⟶ HomotopyCategory.mk iW := adj_g.homEquiv _ _ f₀
      let f₂ : HomotopyCategory.mk (openSubterminal U) ⟶ HomotopyCategory.mk (openSubterminal W') :=
        eqToHom (congrArg HomotopyCategory.mk hU_eq.symm) ≫
          (mapHomotopyCategory g.inverseImage).map f₁ ≫ isoF.inv
      exact (hOpenLe ⟨f₂⟩) hxU
    have hEqW : W' = W := le_antisymm hW'_le hW_le
    rw [← hEqW]
    exact Γ.imageObjects.prop_of_iso isoF.symm hF_mem
  refine Γ.isAlgebraic_iff.2 fun F ↦ ?_
  obtain ⟨K, _, D, c, hD, hc, hSub, ⟨iso⟩⟩ :=
    CellLikeArbitraryBaseConverse.exists_small_subterminal_colimit_sheavesOfSpace F
  have hApex : Γ.imageObjects (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
    refine isStableUnderSmallColimits_iff.1 Γ.isStableUnderSmallColimits_imageObjects c hc fun k ↦ ?_
    rw [hD]
    obtain ⟨isoK⟩ := SpaceSheafSubterminalOpens.nonempty_iso_openSubterminal (hSub k)
    exact Γ.imageObjects.prop_of_iso isoK (hOpenMem _)
  exact Γ.imageObjects.prop_of_iso iso hApex

/-- The global-sections geometric morphism `Γ : Shv([0, ω₁)) ⟶ 𝒮` is algebraic. -/
theorem isAlgebraic_sheafGlobalSections_ordinalSpace :
    (sheafGlobalSectionsGeometricMorphism OrdinalSpace.{u}).IsAlgebraic :=
  isAlgebraic_sheafGlobalSections_of_clopenBasis exists_isClopen_mem_le_ordinalSpace

/-- Every geometric morphism `Shv([0, ω₁)) ⟶ 𝒮` is algebraic. -/
theorem isAlgebraic_of_ordinalSpace
    (q : GeometricMorphism.{u, u + 1} (sheavesOfSpace OrdinalSpace.{u} spaces.{u} : SSet.{u + 1})
      spaces.{u}) :
    q.IsAlgebraic := by
  have hEq := GeometricMorphism.imageObjects_eq_of_areHomotopic
    (areHomotopic_inverseImage_to_spaces q (sheafGlobalSectionsGeometricMorphism OrdinalSpace.{u}))
  rw [q.isAlgebraic_iff]
  intro x
  rw [hEq]
  exact (GeometricMorphism.isAlgebraic_iff _).1 isAlgebraic_sheafGlobalSections_ordinalSpace x

end ClopenBasisAlgebraicity

/-! ### Section 2: Pair-lifting and subterminal separation for preserved `RTop` limit cones -/

section PairLifting

private theorem isIso_homMk_of_edge_val_eq {C : SSet.{u + 1}} [C.Quasicategory]
    {x₁ x₂ y₁ y₂ : C _⦋0⦌} {e₁ : Edge x₁ y₁} {e₂ : Edge x₂ y₂}
    (he : e₁.edge = e₂.edge) (h2 : IsIso (homMk e₂)) : IsIso (homMk e₁) := by
  have hx : x₁ = x₂ := e₁.src_eq.symm.trans (congrArg (C.δ 1) he |>.trans e₂.src_eq)
  have hy : y₁ = y₂ := e₁.tgt_eq.symm.trans (congrArg (C.δ 0) he |>.trans e₂.tgt_eq)
  subst hx hy
  obtain rfl := Edge.ext he
  exact h2

private theorem exists_lift_equivalenceCore_fullSubcategory {C : SSet.{u + 1}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {n : ℕ} (ψ : (Δ[n] : SSet.{u + 1}) ⟶ C)
    (h0 : ∀ v : (Δ[n] : SSet.{u + 1}) _⦋0⦌, P (HomotopyCategory.mk (ψ.app (op ⦋0⦌) v)))
    (h1 : ∀ e : (Δ[n] : SSet.{u + 1}) _⦋1⦌,
      IsIso (homMk (Edge.mk' (ψ.app (op ⦋1⦌) e)))) :
    let : (fullSubcategory C P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
    ∃ ψ' : (Δ[n] : SSet.{u + 1}) ⟶
        (equivalenceCore (fullSubcategory C P : SSet.{u + 1}) : SSet.{u + 1}),
      ψ' ≫ (equivalenceCore (fullSubcategory C P : SSet.{u + 1})).ι ≫
        (fullSubcategory C P).ι = ψ := by
  let : (fullSubcategory C P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  have hRangeP : Subcomplex.range ψ ≤ fullSubcategory C P :=
    range_le_fullSubcategory_of_vertices P ψ h0
  let ψP : (Δ[n] : SSet.{u + 1}) ⟶ (fullSubcategory C P : SSet.{u + 1}) :=
    Subcomplex.lift ψ hRangeP
  have hψP : ψP ≫ (fullSubcategory C P).ι = ψ := Subcomplex.lift_ι ψ hRangeP
  have hRangeCore : Subcomplex.range ψP ≤
      equivalenceCore (fullSubcategory C P : SSet.{u + 1}) := by
    rintro d _ ⟨x, rfl⟩ θ
    let eP := Edge.mk' ((fullSubcategory C P : SSet.{u + 1}).map θ.op (ψP.app d x))
    have heP_map : (eP.map (fullSubcategory C P).ι).edge =
        ψ.app (op ⦋1⦌) ((Δ[n] : SSet.{u + 1}).map θ.op x) := by
      rw [Edge.map_edge, Edge.mk'_edge, ← NatTrans.naturality_apply]
      exact ConcreteCategory.congr_hom (congr_app hψP (op ⦋1⦌)) _
    have hIsoC : IsIso ((mapHomotopyCategory (fullSubcategory C P).ι).map (homMk eP)) := by
      change IsIso (homMk (eP.map (fullSubcategory C P).ι))
      exact isIso_homMk_of_edge_val_eq
        (e₂ := Edge.mk' (ψ.app (op ⦋1⦌) ((Δ[n] : SSet.{u + 1}).map θ.op x)))
        heP_map (h1 ((Δ[n] : SSet.{u + 1}).map θ.op x))
    obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
    let : (mapHomotopyCategory (fullSubcategory C P).ι).ReflectsIsomorphisms :=
      ff.reflectsIsomorphisms
    exact (isIso_homMk_iff_nonempty_invStruct eP).1
      (isIso_of_reflects_iso (homMk eP) (mapHomotopyCategory (fullSubcategory C P).ι))
  refine ⟨Subcomplex.lift ψP hRangeCore, ?_⟩
  rw [← Category.assoc, Subcomplex.lift_ι, hψP]

private theorem hasLift_boundary_succ_succ_equivalenceCore_isoSubterminal
    {C : SSet.{u + 1}} [C.Quasicategory] (a : C _⦋0⦌) (ha : IsTruncatedObject (-1) a) (k : ℕ) :
    let P : ObjectProperty C.HomotopyCategory := fun x ↦ Nonempty (x ≅ HomotopyCategory.mk a)
    let E : SSet.{u + 1} := (equivalenceCore (fullSubcategory C P : SSet.{u + 1}) : SSet.{u + 1})
    HasLiftingProperty (boundary (k + 1 + 1)).ι (terminal.from E) := by
  intro P E
  let : (fullSubcategory C P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  let inc : E ⟶ C := (equivalenceCore (fullSubcategory C P : SSet.{u + 1})).ι ≫
    (fullSubcategory C P).ι
  refine ⟨fun {φ g} sq ↦ ?_⟩
  let vLast := LeanFormalizations.Quasicategories.boundaryLastVertex (k + 1)
  obtain ⟨isoLast⟩ : P (HomotopyCategory.mk ((φ ≫ inc).app (op ⦋0⦌) vLast)) :=
    (mem_fullSubcategory_obj_zero P _).1 (φ.app (op ⦋0⦌) vLast).1.property
  have hLastTrunc : IsTruncatedObject (-1) ((φ ≫ inc).app (op ⦋0⦌) vLast) :=
    (isTruncatedObject_iff_of_iso isoLast (-1)).2 ha
  obtain ⟨ψ, hψ⟩ := (isTruncatedObject_iff_exists_boundary_extension (k := -1)).1
    hLastTrunc (k + 1) (by omega) (φ ≫ inc) rfl
  have h0 : ∀ v : (Δ[k + 1 + 1] : SSet.{u + 1}) _⦋0⦌,
      P (HomotopyCategory.mk (ψ.app (op ⦋0⦌) v)) := by
    intro v
    have hv : v ∈ (boundary (k + 1 + 1)).obj (op ⦋0⦌) := by
      intro hsurj
      have hcard := Fintype.card_le_of_surjective _ hsurj
      simp only [Fintype.card_fin] at hcard
      omega
    let v' : (∂Δ[k + 1 + 1] : SSet.{u + 1}) _⦋0⦌ := ⟨v, hv⟩
    have h := ConcreteCategory.congr_hom (congr_app hψ (op ⦋0⦌)) v'
    rw [NatTrans.comp_app, types_comp_apply] at h
    change ψ.app (op ⦋0⦌) v = (φ ≫ inc).app (op ⦋0⦌) v' at h
    rw [h]
    exact (mem_fullSubcategory_obj_zero P _).1 (φ.app (op ⦋0⦌) v').1.property
  have h1 : ∀ e' : (Δ[k + 1 + 1] : SSet.{u + 1}) _⦋1⦌,
      IsIso (homMk (Edge.mk' (ψ.app (op ⦋1⦌) e'))) := by
    intro e'
    have he' : e' ∈ (boundary (k + 1 + 1)).obj (op ⦋1⦌) := by
      intro hsurj
      have hcard := Fintype.card_le_of_surjective _ hsurj
      simp only [Fintype.card_fin] at hcard
      omega
    let e'' : (∂Δ[k + 1 + 1] : SSet.{u + 1}) _⦋1⦌ := ⟨e', he'⟩
    have h := ConcreteCategory.congr_hom (congr_app hψ (op ⦋1⦌)) e''
    rw [NatTrans.comp_app, types_comp_apply] at h
    change ψ.app (op ⦋1⦌) e' = (φ ≫ inc).app (op ⦋1⦌) e'' at h
    have hCore := (φ.app (op ⦋1⦌) e'').property (𝟙 ⦋1⦌)
    have hEqId : ((fullSubcategory C P : SSet.{u + 1}).map (𝟙 (op ⦋1⦌))
        (φ.app (op ⦋1⦌) e'').1) = (φ.app (op ⦋1⦌) e'').1 := by
      rw [CategoryTheory.Functor.map_id]; rfl
    obtain ⟨invP⟩ := hEqId ▸ hCore
    have hMapIso : IsIso (homMk ((Edge.mk' (φ.app (op ⦋1⦌) e'').1).map (fullSubcategory C P).ι)) :=
      (isIso_homMk_iff_nonempty_invStruct _).2 ⟨invP.map (fullSubcategory C P).ι⟩
    exact isIso_homMk_of_edge_val_eq
      (e₂ := (Edge.mk' (φ.app (op ⦋1⦌) e'').1).map (fullSubcategory C P).ι) h hMapIso
  obtain ⟨ψ', hψ'⟩ := exists_lift_equivalenceCore_fullSubcategory P ψ h0 h1
  refine CommSq.HasLift.mk' ⟨ψ', ?_, terminalIsTerminal.hom_ext _ _⟩
  apply (cancel_mono inc).1
  rw [Category.assoc, hψ', hψ]

/-- If `a` is a subterminal object of a quasicategory `C`, then the equivalence core of the full
subcategory of objects isomorphic to `a` is a contractible Kan complex (its map to the terminal
simplicial set is a trivial Kan fibration). -/
private theorem trivialKanFibrations_terminal_equivalenceCore_isoSubterminal
    {C : SSet.{u + 1}} [C.Quasicategory] (a : C _⦋0⦌) (ha : IsTruncatedObject (-1) a) :
    let P : ObjectProperty C.HomotopyCategory := fun x ↦ Nonempty (x ≅ HomotopyCategory.mk a)
    let E : SSet.{u + 1} := (equivalenceCore (fullSubcategory C P : SSet.{u + 1}) : SSet.{u + 1})
    trivialKanFibrations (terminal.from E) := by
  intro P E
  let : (fullSubcategory C P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  let inc : E ⟶ C := (equivalenceCore (fullSubcategory C P : SSet.{u + 1})).ι ≫
    (fullSubcategory C P).ι
  refine (trivialKanFibrations_iff (terminal.from E)).2 fun n ↦ ?_
  cases n with
  | zero =>
    refine ⟨fun {φ g} sq ↦ ?_⟩
    let aP : (fullSubcategory C P : SSet.{u + 1}) _⦋0⦌ :=
      ⟨a, (mem_fullSubcategory_obj_zero P a).2 ⟨Iso.refl _⟩⟩
    let aE : E _⦋0⦌ := ⟨aP, vertex_mem_equivalenceCore aP⟩
    refine CommSq.HasLift.mk' ⟨SSet.const aE, ?_, terminalIsTerminal.hom_ext _ _⟩
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    exact (x.2 fun j ↦ ⟨0, Fin.ext (by omega)⟩).elim
  | succ m =>
    cases m with
    | zero =>
      refine ⟨fun {φ g} sq ↦ ?_⟩
      -- `n = 1`: `∂Δ[1]` has two vertices `0` and `1`, both isomorphic to `a`.
      let v0 : (∂Δ[1] : SSet.{u + 1}) _⦋0⦌ :=
        ⟨stdSimplex.obj₀Equiv.symm 0, by rw [boundary_obj_eq_univ 0 1 (by omega)]; trivial⟩
      let v1 : (∂Δ[1] : SSet.{u + 1}) _⦋0⦌ :=
        ⟨stdSimplex.obj₀Equiv.symm 1, by rw [boundary_obj_eq_univ 0 1 (by omega)]; trivial⟩
      let x0 : C _⦋0⦌ := (φ ≫ inc).app (op ⦋0⦌) v0
      let x1 : C _⦋0⦌ := (φ ≫ inc).app (op ⦋0⦌) v1
      obtain ⟨iso0⟩ : P (HomotopyCategory.mk x0) :=
        (mem_fullSubcategory_obj_zero P x0).1 ((φ.app (op ⦋0⦌) v0).1.property)
      obtain ⟨iso1⟩ : P (HomotopyCategory.mk x1) :=
        (mem_fullSubcategory_obj_zero P x1).1 ((φ.app (op ⦋0⦌) v1).1.property)
      obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (iso0.hom ≫ iso1.inv)
      have he_iso : IsIso (homMk e) := by rw [he]; infer_instance
      have hψ_ext : (boundary 1).ι ≫ SSet.yonedaEquiv.symm e.edge = φ ≫ inc := by
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        rintro ⟨s, hs⟩
        have hConst : (∃ c : Fin 2, ∀ i : Fin (d.unop.len + 1), stdSimplex.asOrderHom s i = c) := by
          by_contra hnc
          push Not at hnc
          have h0 : ∃ i, stdSimplex.asOrderHom s i = 0 := by
            obtain ⟨i, hi⟩ := hnc 1
            refine ⟨i, ?_⟩
            generalize hh : stdSimplex.asOrderHom s i = w
            fin_cases w
            · rfl
            · exact (hi hh).elim
          have h1 : ∃ j, stdSimplex.asOrderHom s j = 1 := by
            obtain ⟨j, hj⟩ := hnc 0
            refine ⟨j, ?_⟩
            generalize hh : stdSimplex.asOrderHom s j = w
            fin_cases w
            · exact (hj hh).elim
            · rfl
          apply hs
          intro j
          fin_cases j
          · exact h0
          · exact h1
        obtain ⟨c, hc⟩ := hConst
        let vc : (∂Δ[1] : SSet.{u + 1}) _⦋0⦌ :=
          ⟨stdSimplex.obj₀Equiv.symm c, by rw [boundary_obj_eq_univ 0 1 (by omega)]; trivial⟩
        have hs_eq : (⟨s, hs⟩ : (∂Δ[1] : SSet.{u + 1}).obj d) =
            (∂Δ[1] : SSet.{u + 1}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op vc := by
          apply Subtype.ext
          apply stdSimplex.objEquiv.injective
          ext i
          exact congrArg Fin.val (hc i)
        rw [hs_eq, NatTrans.naturality_apply, NatTrans.naturality_apply]
        apply congrArg (C.map (SimplexCategory.const d.unop ⦋0⦌ 0).op)
        fin_cases c
        · change (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x0
          have h1 := e.δ_one_yonedaEquiv_symm
          rw [stdSimplex.δ_one_eq_const] at h1
          have h1' := ConcreteCategory.congr_hom (congr_app h1 (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
          rw [NatTrans.comp_app, types_comp_apply] at h1'
          have h1'' : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
              HomotopyCategory.objEquiv (HomotopyCategory.mk x0) := by
            simpa [SSet.const_app, SSet.yonedaEquiv_symm_zero, SimplexCategory.const_eq_id] using h1'
          exact h1''
        · change (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = x1
          have h0 := e.δ_zero_yonedaEquiv_symm
          rw [stdSimplex.δ_zero_eq_const] at h0
          have h0' := ConcreteCategory.congr_hom (congr_app h0 (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
          rw [NatTrans.comp_app, types_comp_apply] at h0'
          have h0'' : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
              HomotopyCategory.objEquiv (HomotopyCategory.mk x1) := by
            simpa [SSet.const_app, SSet.yonedaEquiv_symm_zero, SimplexCategory.const_eq_id] using h0'
          exact h0''
      obtain ⟨ψ', hψ'⟩ := exists_lift_equivalenceCore_fullSubcategory P
        (SSet.yonedaEquiv.symm e.edge) (fun v ↦ by
        obtain ⟨c, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
        let vc : (∂Δ[1] : SSet.{u + 1}) _⦋0⦌ :=
          ⟨stdSimplex.obj₀Equiv.symm c, by rw [boundary_obj_eq_univ 0 1 (by omega)]; trivial⟩
        have h := ConcreteCategory.congr_hom (congr_app hψ_ext (op ⦋0⦌)) vc
        change (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm c) =
          (φ ≫ inc).app (op ⦋0⦌) vc at h
        rw [h]
        exact (mem_fullSubcategory_obj_zero P _).1 (φ.app (op ⦋0⦌) vc).1.property) (fun e' ↦ by
          generalize hh0 : stdSimplex.asOrderHom e' 0 = h0
          generalize hh1 : stdSimplex.asOrderHom e' 1 = h1
          have hle : h0 ≤ h1 := by
            rw [← hh0, ← hh1]
            exact (stdSimplex.asOrderHom e').monotone (show (0 : Fin 2) ≤ 1 by decide)
          fin_cases h0 <;> fin_cases h1
          · have he' : e' = (Δ[1] : SSet.{u + 1}).σ 0 (stdSimplex.obj₀Equiv.symm 0) := by
              apply stdSimplex.objEquiv.injective; ext i; fin_cases i
              · exact congrArg Fin.val hh0
              · exact congrArg Fin.val hh1
            have hnat := ConcreteCategory.congr_hom
              ((SSet.yonedaEquiv.symm e.edge).naturality (SimplexCategory.σ (0 : Fin 1)).op)
              (stdSimplex.obj₀Equiv.symm 0)
            exact isIso_homMk_of_edge_val_eq (e₂ := Edge.id ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0))) (by rw [he']; exact hnat)
              (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance)
          · have he' : e' = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})) := by
              apply stdSimplex.objEquiv.injective; ext i; fin_cases i
              · exact congrArg Fin.val hh0
              · exact congrArg Fin.val hh1
            exact isIso_homMk_of_edge_val_eq (e₂ := e) (by
              change ((SSet.yonedaEquiv.symm e.edge).app (op ⦋1⦌) e') = e.edge
              rw [he', ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]) he_iso
          · exact absurd hle (by decide)
          · have he' : e' = (Δ[1] : SSet.{u + 1}).σ 0 (stdSimplex.obj₀Equiv.symm 1) := by
              apply stdSimplex.objEquiv.injective; ext i; fin_cases i
              · exact congrArg Fin.val hh0
              · exact congrArg Fin.val hh1
            have hnat := ConcreteCategory.congr_hom
              ((SSet.yonedaEquiv.symm e.edge).naturality (SimplexCategory.σ (0 : Fin 1)).op)
              (stdSimplex.obj₀Equiv.symm 1)
            exact isIso_homMk_of_edge_val_eq (e₂ := Edge.id ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 1))) (by rw [he']; exact hnat)
              (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance))
      refine CommSq.HasLift.mk' ⟨ψ', ?_, terminalIsTerminal.hom_ext _ _⟩
      apply (cancel_mono inc).1
      rw [Category.assoc, hψ', hψ_ext]
    | succ k =>
      exact hasLift_boundary_succ_succ_equivalenceCore_isoSubterminal a ha k

/-- Universe lifting preserves trivial Kan fibrations to the terminal simplicial set. -/
private theorem trivialKanFibrations_terminal_ulift {A : SSet.{u + 1}}
    (hA : trivialKanFibrations (terminal.from A)) :
    trivialKanFibrations (terminal.from ((SSet.uliftFunctor.{u + 2, u + 1}).obj A)) := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  refine (trivialKanFibrations_iff _).2 fun n ↦ ⟨fun {f g} _ ↦ ?_⟩
  let eS : (Δ[n] : SSet.{u + 2}) ≅ L.obj (Δ[n] : SSet.{u + 1}) :=
    NatIso.ofComponents
      (fun _ ↦
        { hom := ↾fun x ↦ ULift.up (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x))
          inv := ↾fun x ↦ stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.down)
          hom_inv_id := rfl
          inv_hom_id := rfl })
      (by intros; rfl)
  let eB : (∂Δ[n] : SSet.{u + 2}) ≅ L.obj (∂Δ[n] : SSet.{u + 1}) :=
    NatIso.ofComponents
      (fun _ ↦
        { hom := ↾fun x ↦ ULift.up ⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1), x.2⟩
          inv := ↾fun x ↦ ⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.down.1), x.down.2⟩
          hom_inv_id := rfl
          inv_hom_id := rfl })
      (by intros; rfl)
  have hInc : eB.hom ≫ L.map (boundary n).ι = (boundary n).ι ≫ eS.hom := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  let f₀ : (∂Δ[n] : SSet.{u + 1}) ⟶ A :=
    { app := fun d ↦ ↾fun x ↦ ((eB.inv ≫ f).app d (ULift.up x)).down
      naturality := fun d₁ d₂ θ ↦ by
        apply ConcreteCategory.hom_ext
        intro x
        have hn := ConcreteCategory.congr_hom ((eB.inv ≫ f).naturality θ)
          (ULift.up x : (L.obj (∂Δ[n] : SSet.{u + 1})).obj d₁)
        exact congrArg ULift.down hn }
  have hf₀ : L.map f₀ = eB.inv ≫ f := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x⟩; rfl
  have hLift : HasLiftingProperty (boundary n).ι (terminal.from A) :=
    (trivialKanFibrations_iff _).1 hA n
  have sq₀ : CommSq f₀ (boundary n).ι (terminal.from A) (terminal.from (Δ[n] : SSet.{u + 1})) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  refine CommSq.HasLift.mk' ⟨eS.hom ≫ L.map sq₀.lift, ?_, terminalIsTerminal.hom_ext _ _⟩
  rw [← Category.assoc, ← hInc, Category.assoc, ← L.map_comp, sq₀.fac_left, hf₀, Iso.hom_inv_id_assoc]

/-- If `b : B ⟶ C` is a subterminal object of `Fun(B, C)`, then the connected component of `b`
in `leftMappingSpace B C` (inside `largeCatInfinity.{u}`) is weakly contractible (lifts against
all monomorphisms over the point). -/
private theorem hasSimplicialHomotopyInverse_terminal_leftMappingSpace_subterminal
    (B C : SmallQuasicategory.{u + 1}) (b : B.1 ⟶ C.1)
    (hb : IsTruncatedObject (-1) (functionSpaceVertexEquiv B.1 C.1 b)) :
    let P : (B.1 ⟶ C.1) → Prop := fun f ↦ AreHomotopic f b
    let hP : ∀ {f g}, AreHomotopic f g → (P f ↔ P g) := fun h ↦
      ⟨fun hf ↦ h.symm.trans hf, fun hg ↦ h.trans hg⟩
    let Q : π₀ (leftMappingSpace (catInfinity.vertexEquiv.symm B)
        (catInfinity.vertexEquiv.symm C)) → Prop :=
      fun c ↦ FiniteLimitColimit.catCylinderComponentPredicate B C P hP
        (mapπ₀ (leftMappingSpaceToCylinderFiber _ _) c)
    HasSimplicialHomotopyInverse
      (terminal.from (LeanFormalizations.Quasicategories.componentSubcomplex Q : SSet.{u + 2})) := by
  intro P hP Q
  let : C.1.Quasicategory := C.2
  let : ((ihom B.1).obj C.1).Quasicategory := quasicategory_ihom B.1 C.1
  let PObj : ObjectProperty ((ihom B.1).obj C.1).HomotopyCategory :=
    fun x ↦ Nonempty (x ≅ HomotopyCategory.mk (functionSpaceVertexEquiv B.1 C.1 b))
  have hSubEq : FiniteLimitColimit.functorSubcategory B.1 C.1 P =
      fullSubcategory ((ihom B.1).obj C.1) PObj := by
    apply Subfunctor.ext
    funext n
    ext s
    change (∀ i : ⦋0⦌ ⟶ n.unop, P ((functionSpaceVertexEquiv B.1 C.1).symm
        (((ihom B.1).obj C.1).map i.op s))) ↔
      ∀ i : ⦋0⦌ ⟶ n.unop, PObj (HomotopyCategory.mk (((ihom B.1).obj C.1).map i.op s))
    refine forall_congr' fun i ↦ ?_
    let f := (functionSpaceVertexEquiv B.1 C.1).symm (((ihom B.1).obj C.1).map i.op s)
    have hf : functionSpaceVertexEquiv B.1 C.1 f = ((ihom B.1).obj C.1).map i.op s :=
      Equiv.apply_symm_apply _ _
    rw [← hf]
    exact (areHomotopic_iff_functionSpaceIsoClass_eq f b).trans
      ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩
  have hTrivCore : trivialKanFibrations (terminal.from
      (equivalenceCore (FiniteLimitColimit.functorSubcategory B.1 C.1 P).toSSet : SSet.{u + 1})) := by
    rw [hSubEq]
    exact trivialKanFibrations_terminal_equivalenceCore_isoSubterminal
      (functionSpaceVertexEquiv B.1 C.1 b) hb
  let : (FiniteLimitColimit.functorSubcategory B.1 C.1 P).toSSet.Quasicategory :=
    hSubEq ▸ fullSubcategory_quasicategory PObj
  let : (equivalenceCore (FiniteLimitColimit.functorSubcategory B.1 C.1 P).toSSet :
      SSet.{u + 1}).KanComplex := equivalenceCore_kanComplex _
  have hTrivLift : trivialKanFibrations
      (terminal.from (FiniteLimitColimit.liftedFunctorCore B C P)) :=
    trivialKanFibrations_terminal_ulift hTrivCore
  let : (⊤_ SSet.{u + 2}).KanComplex :=
    (kanComplex_iff_hornFilling _).2 fun _ _ _ ↦ ⟨terminal.from _, terminal.hom_ext _ _⟩
  have hInvLift : HasSimplicialHomotopyInverse
      (terminal.from (FiniteLimitColimit.liftedFunctorCore B C P)) :=
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ hTrivLift)
  let : (FiniteLimitColimit.liftedFunctorCore B C P).KanComplex :=
    (LeanFormalizations.Quasicategories.kanComplex_ulift_iff _).2 inferInstance
  let : (cylinderMappingFiber (catInfinity.vertexEquiv.symm B)
      (catInfinity.vertexEquiv.symm C)).KanComplex := cylinderMappingFiber_kanComplex _ _
  let : (leftMappingSpace (catInfinity.vertexEquiv.symm B)
      (catInfinity.vertexEquiv.symm C)).KanComplex := leftMappingSpace_kanComplex _ _
  let : (FiniteLimitColimit.catCylinderSelection B C P hP).toSSet.KanComplex :=
    LeanFormalizations.Quasicategories.componentSubcomplex_kanComplex _
  let : (LeanFormalizations.Quasicategories.componentSubcomplex Q : SSet.{u + 2}).KanComplex :=
    LeanFormalizations.Quasicategories.componentSubcomplex_kanComplex _
  have hCmp1 : HasSimplicialHomotopyInverse
      (FiniteLimitColimit.liftFunctorCoreCylinderComparison B C P hP) :=
    (FiniteLimitColimit.homotopyInverse_iff_geometricWeakEquivalence _).2
      (FiniteLimitColimit.geometricWeakEquivalence_liftFunctorCoreCylinderComparison B C P hP)
  have hCmp2 : HasSimplicialHomotopyInverse
      (componentSubcomplexMap (leftMappingSpaceToCylinderFiber _ _) Q
        (FiniteLimitColimit.catCylinderComponentPredicate B C P hP) (fun _ h ↦ h)) :=
    hasSimplicialHomotopyInverse_componentSubcomplexMap _ _ _ (fun _ ↦ Iff.rfl)
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber _ _)
  let K := LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u + 2}
  have h1 : IsIso (K.map (terminal.from (FiniteLimitColimit.liftedFunctorCore B C P))) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hInvLift
  have h2 : IsIso (K.map (FiniteLimitColimit.liftFunctorCoreCylinderComparison B C P hP)) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hCmp1
  have h3 : IsIso (K.map (componentSubcomplexMap (leftMappingSpaceToCylinderFiber _ _) Q
      (FiniteLimitColimit.catCylinderComponentPredicate B C P hP) (fun _ h ↦ h))) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hCmp2
  have hCylTerm : IsIso (K.map (terminal.from
      (FiniteLimitColimit.catCylinderSelection B C P hP).toSSet)) := by
    have hEq : FiniteLimitColimit.liftFunctorCoreCylinderComparison B C P hP ≫
        terminal.from (FiniteLimitColimit.catCylinderSelection B C P hP).toSSet =
        terminal.from (FiniteLimitColimit.liftedFunctorCore B C P) :=
      terminalIsTerminal.hom_ext _ _
    have hComp : IsIso (K.map (FiniteLimitColimit.liftFunctorCoreCylinderComparison B C P hP) ≫
        K.map (terminal.from (FiniteLimitColimit.catCylinderSelection B C P hP).toSSet)) := by
      rw [← K.map_comp, hEq]
      exact h1
    exact IsIso.of_isIso_comp_left
      (K.map (FiniteLimitColimit.liftFunctorCoreCylinderComparison B C P hP)) _
  have hLeftTerm : IsIso (K.map (terminal.from
      (LeanFormalizations.Quasicategories.componentSubcomplex Q : SSet.{u + 2}))) := by
    have hEq : componentSubcomplexMap (leftMappingSpaceToCylinderFiber _ _) Q
        (FiniteLimitColimit.catCylinderComponentPredicate B C P hP) (fun _ h ↦ h) ≫
        terminal.from (FiniteLimitColimit.catCylinderSelection B C P hP).toSSet =
        terminal.from (LeanFormalizations.Quasicategories.componentSubcomplex Q : SSet.{u + 2}) :=
      terminalIsTerminal.hom_ext _ _
    rw [← hEq, K.map_comp]
    infer_instance
  exact (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).1 hLeftTerm

/-- In a left fibration `π : E ⟶ K`, a full subcomplex `E' ⊆ E` on vertices closed under
forward edges of `E` still restricts to a left fibration `E' ⟶ K`. -/
private def forwardClosedSubcomplex {E : SSet.{u + 2}} (P : E _⦋0⦌ → Prop) : E.Subcomplex where
  obj n := Set.ofPred fun s : E.obj n ↦ ∀ i : ⦋0⦌ ⟶ n.unop, P (E.map i.op s)
  map f s hs i := by
    rw [← ConcreteCategory.comp_apply, ← E.map_comp]
    exact hs (i ≫ f.unop)

private theorem isLeftFibration_forwardClosedSubcomplex {E K : SSet.{u + 2}}
    (π : E ⟶ K) (hπ : IsLeftFibration π) (P : E _⦋0⦌ → Prop)
    (hClosed : ∀ {v₀ v₁ : E _⦋0⦌}, Edge v₀ v₁ → P v₀ → P v₁) :
    IsLeftFibration ((forwardClosedSubcomplex P).ι ≫ π) := by
  let E' := forwardClosedSubcomplex P
  intro n i hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  have hLift : HasLiftingProperty (horn (n + 1) i).ι π := hπ n i hi
  have sqE : CommSq (f ≫ E'.ι) (horn (n + 1) i).ι π g :=
    ⟨by rw [Category.assoc, sq.w]⟩
  have hRange : Subcomplex.range sqE.lift ≤ E' := by
    rintro d _ ⟨s, rfl⟩ j
    rw [← NatTrans.naturality_apply]
    let v : (Δ[n + 1] : SSet.{u + 2}) _⦋0⦌ := (Δ[n + 1] : SSet.{u + 2}).map j.op s
    obtain ⟨k, hk⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    rw [show (Δ[n + 1] : SSet.{u + 2}).map j.op s = stdSimplex.obj₀Equiv.symm k from hk.symm]
    cases n with
    | zero =>
      have hi0 : i = 0 := by
        fin_cases i
        · rfl
        · exact absurd hi (by decide)
      subst hi0
      have hv0Mem : stdSimplex.obj₀Equiv.symm (0 : Fin 2) ∈ (horn (0 + 1) 0).obj (op ⦋0⦌) := by
        intro h
        have hmem : (1 : Fin 2) ∈
            Set.range (stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ∪ {0} :=
          h.symm ▸ Set.mem_univ (1 : Fin 2)
        rcases hmem with ⟨t, ht⟩ | h10
        · fin_cases t
          simp [stdSimplex.asOrderHom, stdSimplex.obj₀Equiv] at ht
        · exact absurd h10 (by decide)
      let v0 : (Λ[1, 0] : SSet.{u + 2}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm 0, hv0Mem⟩
      have hv0P : P (sqE.lift.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
        have hEq := ConcreteCategory.congr_hom (congr_app sqE.fac_left (op ⦋0⦌)) v0
        change sqE.lift.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = (f.app (op ⦋0⦌) v0).1 at hEq
        rw [hEq]
        have hp := (f.app (op ⦋0⦌) v0).2 (𝟙 ⦋0⦌)
        simpa using hp
      fin_cases k
      · exact hv0P
      · let e : Edge (sqE.lift.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
            (sqE.lift.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) :=
          Edge.mk (SSet.yonedaEquiv sqE.lift)
            (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const]; rfl)
            (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const]; rfl)
        exact hClosed e hv0P
    | succ m =>
      have hMem : stdSimplex.obj₀Equiv.symm k ∈ (horn (m + 2) i).obj (op ⦋0⦌) := by
        intro h
        have hex : ∃ j : Fin (m + 3), j ≠ i ∧ j ≠ k := by
          by_cases h0 : (0 : Fin (m + 3)) ≠ i ∧ (0 : Fin (m + 3)) ≠ k
          · exact ⟨0, h0⟩
          · by_cases h1 : (1 : Fin (m + 3)) ≠ i ∧ (1 : Fin (m + 3)) ≠ k
            · exact ⟨1, h1⟩
            · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
              · intro h2
                rw [← h2] at h0 h1
                have hk01 : k = 0 ∧ k = 1 := by
                  constructor
                  · by_contra hne; exact h0 ⟨by intro he; exact absurd (congrArg Fin.val he) (by simp), Ne.symm hne⟩
                  · by_contra hne; exact h1 ⟨by intro he; exact absurd (congrArg Fin.val he) (by simp), Ne.symm hne⟩
                exact absurd (congrArg Fin.val (hk01.1.symm.trans hk01.2)) (by simp)
              · intro h2
                rw [← h2] at h0 h1
                have hi01 : i = 0 ∧ i = 1 := by
                  constructor
                  · by_contra hne; exact h0 ⟨Ne.symm hne, by intro he; exact absurd (congrArg Fin.val he) (by simp)⟩
                  · by_contra hne; exact h1 ⟨Ne.symm hne, by intro he; exact absurd (congrArg Fin.val he) (by simp)⟩
                exact absurd (congrArg Fin.val (hi01.1.symm.trans hi01.2)) (by simp)
        obtain ⟨j, hji, hjk⟩ := hex
        have hmem : j ∈
            Set.range (stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.symm k)) ∪ {i} :=
          h.symm ▸ Set.mem_univ j
        rcases hmem with ⟨t, ht⟩ | hjeq
        · fin_cases t; exact hjk ht.symm
        · exact hji hjeq
      let vk : (Λ[m + 2, i] : SSet.{u + 2}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm k, hMem⟩
      have hEq := ConcreteCategory.congr_hom (congr_app sqE.fac_left (op ⦋0⦌)) vk
      change sqE.lift.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) = (f.app (op ⦋0⦌) vk).1 at hEq
      rw [hEq]
      have hp := (f.app (op ⦋0⦌) vk).2 (𝟙 ⦋0⦌)
      simpa using hp
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift sqE.lift hRange, ?_, ?_⟩
  · apply (cancel_mono E'.ι).1
    rw [Category.assoc, Subcomplex.lift_ι, sqE.fac_left]
  · rw [← Category.assoc, Subcomplex.lift_ι, sqE.fac_right]

/-- Extracting the 2-simplex of `P.cone` over an edge `α : k₀ ⟶ k₁` of `K`:
`ToposShape.edgePushforward (P.leg k₁)` is homotopic to
`ToposShape.edgePushforward (P.leg k₀) ≫ ToposShape.edgePushforward (α.map D)`. -/
private theorem areHomotopic_leg_comp_edgePushforward {K : SSet.{u + 2}}
    {D : K ⟶ (rTop.{u} : SSet.{u + 2})} (P : CofilteredRTopLimitCone D)
    {k₀ k₁ : K _⦋0⦌} (α : Edge k₀ k₁) :
    AreHomotopic (ToposShape.edgePushforward (P.leg k₁))
      (ToposShape.edgePushforward (P.leg k₀) ≫ ToposShape.edgePushforward (α.map D)) := by
  let τ : (Δ[2] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) :=
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map
        (Prod.mkHom (𝟙 (Δ[0] : SSet.{u + 2})) (SSet.yonedaEquiv.symm α.edge)) ≫
      P.cone
  have hFace2 : stdSimplex.δ (2 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm (P.leg k₀).edge := by
    have h : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)) =
        SimplexCategory.δ (2 : Fin 3) := by decide
    have hn := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u + 2}
      (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    rw [h, CategoryTheory.Functor.map_id] at hn
    have hδ : stdSimplex.δ (2 : Fin 3) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map
            (Prod.mkHom (𝟙 (Δ[0] : SSet.{u + 2})) (stdSimplex.δ (1 : Fin 2))) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]; exact hn.symm
    have hPair : Prod.mkHom (𝟙 (Δ[0] : SSet.{u + 2})) (stdSimplex.δ (1 : Fin 2)) ≫
        Prod.mkHom (𝟙 (Δ[0] : SSet.{u + 2})) (SSet.yonedaEquiv.symm α.edge) =
        Prod.mkHom (𝟙 (Δ[0] : SSet.{u + 2})) (SSet.const k₀) :=
      Prod.ext (Category.id_comp _)
        (by change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm α.edge = SSet.const k₀
            rw [α.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
    dsimp only [τ]
    rw [← Category.assoc, hδ, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
      ← CategoryTheory.Functor.map_comp, hPair, ← Category.assoc]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  have hFace1 : stdSimplex.δ (1 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm (P.leg k₁).edge := by
    have h : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)) =
        SimplexCategory.δ (1 : Fin 3) := by decide
    have hn := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u + 2}
      (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
    rw [h, CategoryTheory.Functor.map_id] at hn
    have hδ : stdSimplex.δ (1 : Fin 3) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map
            (Prod.mkHom (𝟙 (Δ[0] : SSet.{u + 2})) (stdSimplex.δ (0 : Fin 2))) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]; exact hn.symm
    have hPair : Prod.mkHom (𝟙 (Δ[0] : SSet.{u + 2})) (stdSimplex.δ (0 : Fin 2)) ≫
        Prod.mkHom (𝟙 (Δ[0] : SSet.{u + 2})) (SSet.yonedaEquiv.symm α.edge) =
        Prod.mkHom (𝟙 (Δ[0] : SSet.{u + 2})) (SSet.const k₁) :=
      Prod.ext (Category.id_comp _)
        (by change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm α.edge = SSet.const k₁
            rw [α.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
    dsimp only [τ]
    rw [← Category.assoc, hδ, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
      ← CategoryTheory.Functor.map_comp, hPair, ← Category.assoc]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  have hFace0 : stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm (α.map D).edge := by
    have hδ : stdSimplex.δ (0 : Fin 3) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 2} 0 1).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2}) := by
      rw [Iso.comp_inv_eq]
      have h : SimplexCategory.δ (0 : Fin 3) = AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ := by decide
      change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) = _
      rw [h]
      exact (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr.{u + 2} 0 1).symm
    dsimp only [τ]
    rw [← Category.assoc, hδ, ← Category.assoc (simplicialJoinInr _ _),
      simplicialJoinInr_naturality, Category.assoc]
    have hbase : simplicialJoinInr (Δ[0] : SSet.{u + 2}) K ≫ P.cone = D := P.cone_base
    rw [hbase]
    exact SSet.yonedaEquiv_symm_comp α.edge D
  refine areHomotopic_edgePushforward_comp (Edge.CompStruct.mk (SSet.yonedaEquiv τ) ?_ ?_ ?_)
  · rw [← stdSimplex.yonedaEquiv_δ_comp, hFace2, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, hFace0, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, hFace1, Equiv.apply_symm_apply]

/-! #### Undercategory vertices, transport, and simultaneous lifting / uniqueness -/

/-- The edge `vB ⟶ pB(u)` in `largeCatInfinity.{u}` represented by a vertex `u` of the
undercategory `largeCatInfinity_{vB/}`. -/
private def undercategoryEdge (B : SmallQuasicategory.{u + 1})
    (u : (simplicialUndercategory (SSet.const (catInfinity.vertexEquiv.symm B) :
      (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})) _⦋0⦌) :
    Edge (catInfinity.vertexEquiv.symm B)
      ((simplicialUndercategoryProjection (SSet.const (catInfinity.vertexEquiv.symm B) :
        (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})).app (op ⦋0⦌) u) := by
  let vB := catInfinity.vertexEquiv.symm B
  let f := (simplicialUndercategoryVertexEquiv (SSet.const vB) u).val
  refine Edge.mk (SSet.yonedaEquiv
    ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ f)) ?_ ?_
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    have hδ1 : stdSimplex.δ (1 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 2} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2}) := by
      rw [Iso.comp_inv_eq]
      have h : SimplexCategory.δ (1 : Fin 2) = AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ := by decide
      change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = _
      rw [h]
      exact (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl.{u + 2} 0 0).symm
    rw [hδ1, (simplicialUndercategoryVertexEquiv (SSet.const vB) u).property,
      SSet.yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    have hδ0 : stdSimplex.δ (0 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 2} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2}) := by
      rw [Iso.comp_inv_eq]
      have h : SimplexCategory.δ (0 : Fin 2) = AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ := by decide
      change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) = _
      rw [h]
      exact (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr.{u + 2} 0 0).symm
    rw [hδ0]
    have hp := simplicialUndercategoryProjection_homEquiv (SSet.const vB) (SSet.yonedaEquiv.symm u)
    rw [← simplicialUndercategoryVertexEquiv_apply_val] at hp
    rw [← hp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The functor `B ⟶ C` represented by a vertex `u` of `largeCatInfinity_{B/}` lying over `y`. -/
private def undercategoryFunctor (B : SmallQuasicategory.{u + 1})
    (u : (simplicialUndercategory (SSet.const (catInfinity.vertexEquiv.symm B) :
      (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})) _⦋0⦌) :
    B.1 ⟶ vertexCarrier ((simplicialUndercategoryProjection (SSet.const (catInfinity.vertexEquiv.symm B) :
      (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})).app (op ⦋0⦌) u) :=
  eqToHom (congrArg Subtype.val (Equiv.apply_symm_apply catInfinity.vertexEquiv B)).symm ≫
    eqToHom (congrArg vertexCarrier (undercategoryEdge B u).src_eq).symm ≫
    edgeFunctor (undercategoryEdge B u).edge ≫
    eqToHom (congrArg vertexCarrier (undercategoryEdge B u).tgt_eq)

private theorem undercategoryEdge_eq (B : SmallQuasicategory.{u + 1})
    (u : (simplicialUndercategory (SSet.const (catInfinity.vertexEquiv.symm B) :
      (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})) _⦋0⦌) :
    SSet.yonedaEquiv.symm (undercategoryEdge B u).edge =
      ((catInfinity.edgeEquiv.{u + 1} B
        (catInfinity.vertexEquiv.{u + 1}
          ((simplicialUndercategoryProjection (SSet.const (catInfinity.vertexEquiv.symm B) :
            (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})).app (op ⦋0⦌) u))).symm
        (undercategoryFunctor B u)).val := by
  let s := (undercategoryEdge B u).edge
  have hsrc : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 s) = B := by
    rw [(undercategoryEdge B u).src_eq, Equiv.apply_symm_apply]
  have htgt : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 s) =
      catInfinity.vertexEquiv.{u + 1}
        ((simplicialUndercategoryProjection (SSet.const (catInfinity.vertexEquiv.symm B) :
          (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})).app (op ⦋0⦌) u) :=
    congrArg catInfinity.vertexEquiv.{u + 1} (undercategoryEdge B u).tgt_eq
  have hEq : undercategoryFunctor B u =
      eqToHom (congrArg Subtype.val hsrc).symm ≫ edgeFunctor s ≫
        eqToHom (congrArg Subtype.val htgt) := by
    dsimp only [undercategoryFunctor]
    rw [← Category.assoc, eqToHom_trans]
  rw [hEq]
  have h1 : ∀ (s' : (largeCatInfinity.{u}) _⦋1⦌)
      (hs' : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 s') = B)
      (ht' : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 s') =
        catInfinity.vertexEquiv.{u + 1}
          ((simplicialUndercategoryProjection (SSet.const (catInfinity.vertexEquiv.symm B) :
            (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})).app (op ⦋0⦌) u)),
      SSet.yonedaEquiv.symm s' =
        ((catInfinity.edgeEquiv.{u + 1} B
          (catInfinity.vertexEquiv.{u + 1}
            ((simplicialUndercategoryProjection (SSet.const (catInfinity.vertexEquiv.symm B) :
              (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})).app (op ⦋0⦌) u))).symm
          (eqToHom (congrArg Subtype.val hs').symm ≫ edgeFunctor s' ≫
            eqToHom (congrArg Subtype.val ht'))).val := by
    intro s' hs' ht'
    obtain ⟨e, rfl⟩ := SSet.yonedaEquiv.surjective s'
    rw [Equiv.symm_apply_apply]
    exact coherentEdge_eq_symm e hs' ht'
  exact h1 s hsrc htgt

/-- Transporting `undercategoryFunctor` along an edge of `largeCatInfinity_{B/}` lying over
an edge `β` of `rTop.{u}`. -/
private theorem areHomotopic_undercategoryFunctor_edge (B : SmallQuasicategory.{u + 1})
    {u₀ u₁ : (simplicialUndercategory (SSet.const (catInfinity.vertexEquiv.symm B) :
      (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})) _⦋0⦌}
    (e : Edge u₀ u₁) {x₀ x₁ : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (β : Edge x₀ x₁)
    (h₀ : (simplicialUndercategoryProjection (SSet.const (catInfinity.vertexEquiv.symm B) :
      (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})).app (op ⦋0⦌) u₀ = x₀.1)
    (h₁ : (simplicialUndercategoryProjection (SSet.const (catInfinity.vertexEquiv.symm B) :
      (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})).app (op ⦋0⦌) u₁ = x₁.1)
    (he : (e.map (simplicialUndercategoryProjection (SSet.const (catInfinity.vertexEquiv.symm B) :
      (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}))).edge = β.edge.1) :
    AreHomotopic (undercategoryFunctor B u₁ ≫ eqToHom (congrArg vertexCarrier h₁))
      ((undercategoryFunctor B u₀ ≫ eqToHom (congrArg vertexCarrier h₀)) ≫
        ToposShape.edgePushforward β) := by
  let vB := catInfinity.vertexEquiv.symm B
  let pB := simplicialUndercategoryProjection (SSet.const vB :
    (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
  let g := (simplicialUndercategoryHomEquiv (SSet.const vB) Δ[1] (SSet.yonedaEquiv.symm e.edge)).val
  let τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv ≫ g
  have hFace2 : stdSimplex.δ (2 : Fin 3) ≫ τ =
      SSet.yonedaEquiv.symm (undercategoryEdge B u₀).edge := by
    have h : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)) =
        SimplexCategory.δ (2 : Fin 3) := by decide
    have hn := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u + 2}
      (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    rw [h, CategoryTheory.Functor.map_id] at hn
    have hδ : stdSimplex.δ (2 : Fin 3) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map
            (Prod.mkHom (𝟙 (Δ[0] : SSet.{u + 2})) (stdSimplex.δ (1 : Fin 2))) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]; exact hn.symm
    dsimp only [τ, g]
    rw [← Category.assoc, hδ, Category.assoc]
    have hnat := simplicialUndercategoryHomEquiv_naturality (SSet.const vB)
      (stdSimplex.δ (1 : Fin 2)) (SSet.yonedaEquiv.symm e.edge)
    rw [← hnat, e.δ_one_yonedaEquiv_symm, ← simplicialUndercategoryVertexEquiv_apply_val]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  have hFace1 : stdSimplex.δ (1 : Fin 3) ≫ τ =
      SSet.yonedaEquiv.symm (undercategoryEdge B u₁).edge := by
    have h : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)) =
        SimplexCategory.δ (1 : Fin 3) := by decide
    have hn := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u + 2}
      (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
    rw [h, CategoryTheory.Functor.map_id] at hn
    have hδ : stdSimplex.δ (1 : Fin 3) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map
            (Prod.mkHom (𝟙 (Δ[0] : SSet.{u + 2})) (stdSimplex.δ (0 : Fin 2))) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]; exact hn.symm
    dsimp only [τ, g]
    rw [← Category.assoc, hδ, Category.assoc]
    have hnat := simplicialUndercategoryHomEquiv_naturality (SSet.const vB)
      (stdSimplex.δ (0 : Fin 2)) (SSet.yonedaEquiv.symm e.edge)
    rw [← hnat, e.δ_zero_yonedaEquiv_symm, ← simplicialUndercategoryVertexEquiv_apply_val]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  have hFace0 : stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm β.edge.1 := by
    have hδ : stdSimplex.δ (0 : Fin 3) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 2} 0 1).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2}) := by
      rw [Iso.comp_inv_eq]
      have h : SimplexCategory.δ (0 : Fin 3) = AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ := by decide
      change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) = _
      rw [h]
      exact (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr.{u + 2} 0 1).symm
    dsimp only [τ, g]
    rw [← Category.assoc, hδ, ← simplicialUndercategoryProjection_homEquiv,
      SSet.yonedaEquiv_symm_comp, ← he]
    rfl
  have hEdgeComp : ∀ {y₀ y₁ : largeCatInfinity.{u} _⦋0⦌} (hy : y₀ = y₁)
      (f : B.1 ⟶ vertexCarrier y₀),
      ((catInfinity.edgeEquiv.{u + 1} B (catInfinity.vertexEquiv.{u + 1} y₁)).symm
        (f ≫ eqToHom (congrArg vertexCarrier hy))).val =
        ((catInfinity.edgeEquiv.{u + 1} B (catInfinity.vertexEquiv.{u + 1} y₀)).symm f).val := by
    rintro y₀ _ rfl f
    simp
  have hBetaEq : SSet.yonedaEquiv.symm β.edge.1 =
      ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv.{u + 1} x₀.1)
        (catInfinity.vertexEquiv.{u + 1} x₁.1)).symm (ToposShape.edgePushforward β)).val :=
    ToposShape.edge_eq β
  refine areHomotopic_of_twoSimplex τ ?_ ?_ ?_
  · rw [hFace2, undercategoryEdge_eq, hEdgeComp h₀]
  · rw [hFace0, hBetaEq]
  · rw [hFace1, undercategoryEdge_eq, hEdgeComp h₁]

set_option maxHeartbeats 600000 in
/-- Agreement between `undercategoryFunctor` on a fiber vertex of `pullback pB (const y)` and
`FiniteLimitColimit.catEdgeFunctor` on the corresponding vertex of `leftMappingSpace vB y`
mapped into `cylinderMappingFiber vB y`. -/
private theorem undercategoryFunctor_eq_catEdgeFunctor_leftMappingSpace
    (B C : SmallQuasicategory.{u + 1})
    (v : (pullback (simplicialUndercategoryProjection (SSet.const (catInfinity.vertexEquiv.symm B) :
      (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}))
      (SSet.const (catInfinity.vertexEquiv.symm C) :
        (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})) _⦋0⦌) :
    let vB := catInfinity.vertexEquiv.symm B
    let vC := catInfinity.vertexEquiv.symm C
    let pB := simplicialUndercategoryProjection (SSet.const vB :
      (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    let u := (pullback.fst pB (SSet.const vC)).app (op ⦋0⦌) v
    let hu : pB.app (op ⦋0⦌) u = vC := by
      have h := ConcreteCategory.congr_hom (congr_app (pullback.condition (f := pB)
        (g := SSet.const vC)) (op ⦋0⦌)) v
      exact h.trans (by simp [SSet.const_app])
    let w := (simplicialUndercategoryPointFiberIsoLeftMappingSpace vB vC).hom.app (op ⦋0⦌) v
    undercategoryFunctor B u ≫ eqToHom (congrArg vertexCarrier hu) ≫
      eqToHom (congrArg Subtype.val (Equiv.apply_symm_apply catInfinity.vertexEquiv C)) =
      FiniteLimitColimit.catEdgeFunctor
        (cylinderMappingFiberVertexEquiv vB vC
          ((leftMappingSpaceToCylinderFiber vB vC).app (op ⦋0⦌) w)) := by
  intro vB vC pB u hu w
  -- Show both sides correspond under `catInfinity.edgeEquiv B C` to the same 1-simplex of `largeCatInfinity`.
  apply (catInfinity.edgeEquiv.{u + 1} B C).symm.injective
  apply Subtype.ext
  have hLHS : ((catInfinity.edgeEquiv.{u + 1} B C).symm
      (undercategoryFunctor B u ≫ eqToHom (congrArg vertexCarrier hu) ≫
        eqToHom (congrArg Subtype.val (Equiv.apply_symm_apply catInfinity.vertexEquiv C)))).val =
      SSet.yonedaEquiv.symm (undercategoryEdge B u).edge := by
    have hEq : catInfinity.vertexEquiv.{u + 1} (pB.app (op ⦋0⦌) u) = C := by
      rw [hu, Equiv.apply_symm_apply]
    have hC : ∀ (C' : SmallQuasicategory.{u + 1}) (h : C' = C) (f : B.1 ⟶ C'.1),
        ((catInfinity.edgeEquiv.{u + 1} B C).symm (f ≫ eqToHom (congrArg Subtype.val h))).val =
          ((catInfinity.edgeEquiv.{u + 1} B C').symm f).val := by
      rintro C' rfl f; simp
    have h1 : undercategoryFunctor B u ≫ eqToHom (congrArg vertexCarrier hu) ≫
        eqToHom (congrArg Subtype.val (Equiv.apply_symm_apply catInfinity.vertexEquiv C)) =
        undercategoryFunctor B u ≫ eqToHom (congrArg Subtype.val hEq) := by
      simp [eqToHom_trans]
    rw [h1, hC _ hEq, ← undercategoryEdge_eq B u]
  rw [hLHS]
  -- On the RHS, `catEdgeFunctor` has `.symm.val = SSet.yonedaEquiv.symm e.edge`.
  have hRHS : ((catInfinity.edgeEquiv.{u + 1} B C).symm
      (FiniteLimitColimit.catEdgeFunctor
        (cylinderMappingFiberVertexEquiv vB vC
          ((leftMappingSpaceToCylinderFiber vB vC).app (op ⦋0⦌) w)))).val =
      SSet.yonedaEquiv.symm
        (cylinderMappingFiberVertexEquiv vB vC
          ((leftMappingSpaceToCylinderFiber vB vC).app (op ⦋0⦌) w)).edge :=
    congrArg Subtype.val (Equiv.symm_apply_apply (catInfinity.edgeEquiv.{u + 1} B C) _)
  rw [hRHS]
  -- Identify the underlying 1-simplex in `largeCatInfinity`.
  have hCyl := LeanFormalizations.Quasicategories.leftMappingSpaceToCylinderFiber_computation
    vB vC (SSet.yonedaEquiv.symm w)
  rw [SSet.yonedaEquiv_symm_comp] at hCyl
  have hCylEdge : SSet.yonedaEquiv.symm
      (cylinderMappingFiberVertexEquiv vB vC
        ((leftMappingSpaceToCylinderFiber vB vC).app (op ⦋0⦌) w)).edge =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        (leftMappingSpaceHomEquiv Δ[0] vB vC (SSet.yonedaEquiv.symm w)).val := by
    have hLift : CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u + 2}))
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin.{u + 2} 0 =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv := by
      apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom).1
      rw [Category.assoc, LeanFormalizations.Quasicategories.cylinderToPrefixPointJoin_zero_comp_std,
        CartesianMonoidalCategory.lift_fst, Iso.inv_hom_id]
    have hEval : SSet.yonedaEquiv.symm
        (cylinderMappingFiberVertexEquiv vB vC
          ((leftMappingSpaceToCylinderFiber vB vC).app (op ⦋0⦌) w)).edge =
        CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u + 2}))
          (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
          (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv vB vC
            (SSet.yonedaEquiv.symm
              ((leftMappingSpaceToCylinderFiber vB vC).app (op ⦋0⦌) w))).val := by
      let z := (leftMappingSpaceToCylinderFiber vB vC).app (op ⦋0⦌) w
      let i := LeanFormalizations.Quasicategories.cylinderMappingFiberInclusion vB vC
      change SSet.yonedaEquiv.symm
        (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge (i.app (op ⦋0⦌) z)).edge = _
      rw [LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_edge_uncurry,
        Equiv.symm_apply_apply]
      have hU1 : (SSet.unitHomEquiv _).symm (i.app (op ⦋0⦌) z) =
          stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u + 2}) ≫ SSet.yonedaEquiv.symm z ≫ i := by
        apply (SSet.unitHomEquiv _).injective
        rw [Equiv.apply_symm_apply]
        change i.app (op ⦋0⦌) z = i.app (op ⦋0⦌) ((SSet.yonedaEquiv.symm z).app (op ⦋0⦌)
          ((stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u + 2})).app (op ⦋0⦌) PUnit.unit))
        have hpt : (stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u + 2})).app (op ⦋0⦌) PUnit.unit =
            stdSimplex.obj₀Equiv.symm 0 :=
          stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
        rw [hpt]
        have hY : (SSet.yonedaEquiv.symm z).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
            SSet.yonedaEquiv (SSet.yonedaEquiv.symm z) :=
          congrArg ((SSet.yonedaEquiv.symm z).app (op ⦋0⦌))
            (stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))
        rw [hY, Equiv.apply_symm_apply]
      have hU2 : (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv vB vC
          (SSet.yonedaEquiv.symm z)).val = uncurry (SSet.yonedaEquiv.symm z ≫ i) :=
        LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv_uncurry vB vC
          (SSet.yonedaEquiv.symm z)
      rw [hU2, hU1]
      change (ρ_ (Δ[1] : SSet.{u + 2})).inv ≫
        uncurry (stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u + 2}) ≫ SSet.yonedaEquiv.symm z ≫ i) = _
      rw [uncurry_natural_left, ← Category.assoc]
      congr 1
    rw [hEval, hCyl, ← Category.assoc, hLift]
  rw [hCylEdge]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      (simplicialUndercategoryVertexEquiv (SSet.const vB) u).val)) = _
  rw [Equiv.symm_apply_apply]
  congr 1
  have hFst := simplicialUndercategoryPointFiberIsoLeftMappingSpace_fst vB vC
  have hMap : SSet.yonedaEquiv.symm w ≫
      pullback.fst (LeanFormalizations.Quasicategories.joinExtensionsProjection (SSet.const vB))
        (SSet.const vC) =
      SSet.yonedaEquiv.symm u ≫ (simplicialUndercategoryIsoShared (SSet.const vB)).hom := by
    dsimp only [w, u]
    rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, hFst, ← Category.assoc,
      SSet.yonedaEquiv_symm_comp]
  rw [simplicialUndercategoryVertexEquiv_apply_val,
    simplicialUndercategoryHomEquiv_stdSimplex_right,
    LeanFormalizations.Quasicategories.leftMappingSpaceHomEquiv_standard_val,
    hMap, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact (simplicialUndercategoryIsoShared_hom_app_right (SSet.const vB) (op ⦋0⦌) u).symm

/-- The underlying section `S ⟶ X` of a vertex of `sectionSpace p g`. -/
private def sectionVertexMap {S X Y : SSet.{u + 2}} {p : X ⟶ Y} {g : S ⟶ Y}
    (σ : (sectionSpace p g) _⦋0⦌) : S ⟶ X :=
  CartesianMonoidalCategory.lift (𝟙 S) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
    (sectionSpaceHomEquiv p g (Δ[0] : SSet.{u + 2}) (SSet.yonedaEquiv.symm σ)).val

private theorem sectionVertexMap_comp {S X Y : SSet.{u + 2}} {p : X ⟶ Y} {g : S ⟶ Y}
    (σ : (sectionSpace p g) _⦋0⦌) : sectionVertexMap σ ≫ p = g := by
  dsimp only [sectionVertexMap]
  rw [Category.assoc, (sectionSpaceHomEquiv p g (Δ[0] : SSet.{u + 2}) _).property,
    ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]

private theorem uncurry_comp_pre {A B C D : SSet.{u + 2}}
    (f : B ⟶ (ihom C).obj D) (a : A ⟶ C) :
    uncurry (f ≫ (pre a).app D) = (a ▷ B) ≫ uncurry f := by
  rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, uncurry_eq]

private theorem sectionVertexMap_sectionSpaceRestriction {S T X Y : SSet.{u + 2}}
    (i : T ⟶ S) {p : X ⟶ Y} {g : S ⟶ Y} {g' : T ⟶ Y} (hg : i ≫ g = g')
    (τ : (sectionSpace p g) _⦋0⦌) :
    sectionVertexMap ((sectionSpaceRestriction i p g ≫
      (pullback.congrHom rfl (congrArg LeanFormalizations.Quasicategories.functionSpaceDiagramPoint hg)).hom).app
      (op ⦋0⦌) τ) = i ≫ sectionVertexMap τ := by
  have hUn : ∀ {A : SSet.{u + 2}} {q : A ⟶ Y} (σ : (sectionSpace p q) _⦋0⦌),
      (sectionSpaceHomEquiv p q (Δ[0] : SSet.{u + 2}) (SSet.yonedaEquiv.symm σ)).val =
        uncurry (SSet.yonedaEquiv.symm σ ≫ pullback.fst ((ihom A).map p)
          (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint q)) := fun _ ↦ rfl
  have hCongr : (pullback.congrHom rfl
      (congrArg LeanFormalizations.Quasicategories.functionSpaceDiagramPoint hg)).hom ≫
      pullback.fst ((ihom T).map p) (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint g') =
      pullback.fst ((ihom T).map p)
        (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint (i ≫ g)) := by
    simp [pullback.congrHom]
  dsimp only [sectionVertexMap]
  rw [hUn, hUn, ← SSet.yonedaEquiv_symm_comp, Category.assoc, Category.assoc, hCongr,
    sectionSpaceRestriction, pullback.lift_fst, ← Category.assoc (SSet.yonedaEquiv.symm τ),
    uncurry_comp_pre, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem sectionVertexMap_pointFiber_fst {S X Y : SSet.{u + 2}} {p : X ⟶ Y} {g : S ⟶ Y}
    (a : (Δ[0] : SSet.{u + 2}) ⟶ S) {y : Y _⦋0⦌} (ha : a ≫ g = SSet.const y)
    (σ : (sectionSpace p g) _⦋0⦌) :
    (pullback.fst p (SSet.const y)).app (op ⦋0⦌)
      ((pointSectionEvaluation p g a ≫ (pullback.congrHom rfl ha).hom).app
        (op ⦋0⦌) σ) = (sectionVertexMap σ).app (op ⦋0⦌) (SSet.yonedaEquiv a) := by
  have hCongr : (pullback.congrHom rfl ha).hom ≫ pullback.fst p (SSet.const y) =
      pullback.fst p (a ≫ g) := by
    simp [pullback.congrHom]
  have hEq1 : pointSectionEvaluation p g a ≫ (pullback.congrHom rfl ha).hom ≫
      pullback.fst p (SSet.const y) =
      pullback.fst ((ihom S).map p) (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint g) ≫
        (pre a).app X ≫ LeanFormalizations.Quasicategories.pointCotensorNatIso.hom.app X := by
    dsimp only [pointSectionEvaluation]
    rw [Category.assoc, hCongr,
      LeanFormalizations.Quasicategories.pointSectionSpaceIso_hom_fst,
      sectionSpaceRestriction, pullback.lift_fst_assoc, Category.assoc]
  have hApp := ConcreteCategory.congr_hom (congr_app hEq1 (op ⦋0⦌)) σ
  change (pullback.fst p (SSet.const y)).app (op ⦋0⦌)
      ((pointSectionEvaluation p g a ≫ (pullback.congrHom rfl ha).hom).app
        (op ⦋0⦌) σ) = _ at hApp
  rw [hApp]
  have hPt := LeanFormalizations.Quasicategories.pointCotensorNatIso_hom_app X
  rw [NatTrans.comp_app, types_comp_apply, NatTrans.comp_app, types_comp_apply, hPt]
  have hMor : SSet.yonedaEquiv.symm σ ≫ pullback.fst ((ihom S).map p)
      (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint g) ≫
      (pre a).app X ≫
      CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (ihom.ev Δ[0]).app X = a ≫ sectionVertexMap σ := by
    dsimp only [sectionVertexMap]
    let f₀ := SSet.yonedaEquiv.symm σ ≫ pullback.fst ((ihom S).map p)
      (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint g)
    have hUn : uncurry f₀ =
        (sectionSpaceHomEquiv p g (Δ[0] : SSet.{u + 2}) (SSet.yonedaEquiv.symm σ)).val := rfl
    rw [← Category.assoc a, ← hUn]
    have hPre : f₀ ≫ (pre a).app X = curry ((a ▷ Δ[0]) ≫ uncurry f₀) := by
      apply uncurry_injective
      rw [uncurry_curry, uncurry_comp_pre]
    have hLHS : SSet.yonedaEquiv.symm σ ≫ pullback.fst ((ihom S).map p)
        (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint g) ≫
        (pre a).app X ≫
        CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (ihom.ev Δ[0]).app X =
        (f₀ ≫ (pre a).app X) ≫
          CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
          (ihom.ev Δ[0]).app X := by
      simp only [f₀, Category.assoc]
    rw [hLHS, hPre]
    have hEv : curry ((a ▷ Δ[0]) ≫ uncurry f₀) ≫
        CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (ihom.ev Δ[0]).app X =
        CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
          (a ▷ Δ[0]) ≫ uncurry f₀ := by
      have hComp : curry ((a ▷ Δ[0]) ≫ uncurry f₀) ≫
          CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) =
          CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
            ((Δ[0] : SSet.{u + 2}) ◁ curry ((a ▷ Δ[0]) ≫ uncurry f₀)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [← Category.assoc, hComp, Category.assoc, ← uncurry_eq, uncurry_curry]
    rw [hEv, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst_assoc]
      rw [CartesianMonoidalCategory.lift_fst, Category.comp_id,
        show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[0]) =
          𝟙 Δ[0] from stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hRes := ConcreteCategory.congr_hom (congr_app hMor (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm 0)
  rw [NatTrans.comp_app, types_comp_apply] at hRes
  have hY : SSet.yonedaEquiv a = a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :=
    congrArg (a.app (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))
  rw [hY]
  simpa [SSet.yonedaEquiv_symm_zero, SSet.const_app] using hRes

set_option maxHeartbeats 600000 in
private theorem sectionVertexMap_functor_of_same_pi0 {S : SSet.{u + 2}}
    (B : SmallQuasicategory.{u + 1}) (g : S ⟶ (rTop.{u} : SSet.{u + 2}))
    {σ₁ σ₂ : (sectionSpace (simplicialUndercategoryProjection
      (SSet.const (catInfinity.vertexEquiv.symm B) :
        (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})) (g ≫ rTop.{u}.ι)) _⦋0⦌}
    (hπ₀ : π₀.mk σ₁ = π₀.mk σ₂) (s : S _⦋0⦌) :
    let vB := catInfinity.vertexEquiv.symm B
    let _pB := simplicialUndercategoryProjection (SSet.const vB :
      (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    AreHomotopic
      (undercategoryFunctor B ((sectionVertexMap σ₁).app (op ⦋0⦌) s) ≫
        eqToHom (congrArg vertexCarrier
          (ConcreteCategory.congr_hom (congr_app (sectionVertexMap_comp σ₁) (op ⦋0⦌)) s)))
      (undercategoryFunctor B ((sectionVertexMap σ₂).app (op ⦋0⦌) s) ≫
        eqToHom (congrArg vertexCarrier
          (ConcreteCategory.congr_hom (congr_app (sectionVertexMap_comp σ₂) (op ⦋0⦌)) s))) := by
  intro vB pB
  let ev := pointSectionEvaluation pB (g ≫ rTop.{u}.ι) (SSet.const s : (Δ[0] : SSet.{u + 2}) ⟶ S)
  let C : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv (g.app (op ⦋0⦌) s).1
  have hgs : (SSet.const s : (Δ[0] : SSet.{u + 2}) ⟶ S) ≫ (g ≫ rTop.{u}.ι) =
      (SSet.const (catInfinity.vertexEquiv.symm C) : (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) := by
    rw [SSet.const_comp, Equiv.symm_apply_apply]; rfl
  let ePt : pullback pB (SSet.const s ≫ (g ≫ rTop.{u}.ι)) ≅
      leftMappingSpace vB (catInfinity.vertexEquiv.symm C) :=
    pullback.congrHom rfl hgs ≪≫
      simplicialUndercategoryPointFiberIsoLeftMappingSpace vB (catInfinity.vertexEquiv.symm C)
  have hMap : mapπ₀ (ev ≫ ePt.hom ≫ leftMappingSpaceToCylinderFiber vB
      (catInfinity.vertexEquiv.symm C)) (π₀.mk σ₁) =
      mapπ₀ (ev ≫ ePt.hom ≫ leftMappingSpaceToCylinderFiber vB
        (catInfinity.vertexEquiv.symm C)) (π₀.mk σ₂) := congrArg _ hπ₀
  rw [mapπ₀_mk, mapπ₀_mk] at hMap
  have hFun : ∀ σ : (sectionSpace pB (g ≫ rTop.{u}.ι)) _⦋0⦌,
      undercategoryFunctor B ((sectionVertexMap σ).app (op ⦋0⦌) s) ≫
        eqToHom (congrArg vertexCarrier
          (ConcreteCategory.congr_hom (congr_app (sectionVertexMap_comp σ) (op ⦋0⦌)) s)) =
        FiniteLimitColimit.catEdgeFunctor
          (cylinderMappingFiberVertexEquiv vB (catInfinity.vertexEquiv.symm C)
            ((ev ≫ ePt.hom ≫ leftMappingSpaceToCylinderFiber vB
              (catInfinity.vertexEquiv.symm C)).app (op ⦋0⦌) σ)) := by
    intro σ
    let v₀ := (ev ≫ (pullback.congrHom rfl hgs).hom).app (op ⦋0⦌) σ
    have hAg := undercategoryFunctor_eq_catEdgeFunctor_leftMappingSpace B C v₀
    have hU : (pullback.fst pB (SSet.const (catInfinity.vertexEquiv.symm C))).app (op ⦋0⦌) v₀ =
        (sectionVertexMap σ).app (op ⦋0⦌) s :=
      (sectionVertexMap_pointFiber_fst (SSet.const s : (Δ[0] : SSet.{u + 2}) ⟶ S) hgs σ).trans
        (by rw [SSet.yonedaEquiv_const])
    have hE : (ev ≫ ePt.hom ≫ leftMappingSpaceToCylinderFiber vB
        (catInfinity.vertexEquiv.symm C)).app (op ⦋0⦌) σ =
        (leftMappingSpaceToCylinderFiber vB (catInfinity.vertexEquiv.symm C)).app (op ⦋0⦌)
          ((simplicialUndercategoryPointFiberIsoLeftMappingSpace vB
            (catInfinity.vertexEquiv.symm C)).hom.app (op ⦋0⦌) v₀) := rfl
    rw [hE, ← hAg]
    have hEqU : ∀ {u₁ u₂} (hu : u₁ = u₂) (hx₁ : pB.app (op ⦋0⦌) u₁ = (g.app (op ⦋0⦌) s).1)
        (hx₂ : pB.app (op ⦋0⦌) u₂ = catInfinity.vertexEquiv.symm C),
        undercategoryFunctor B u₁ ≫ eqToHom (congrArg vertexCarrier hx₁) =
          undercategoryFunctor B u₂ ≫ eqToHom (congrArg vertexCarrier hx₂) ≫
            eqToHom (congrArg Subtype.val (Equiv.apply_symm_apply catInfinity.vertexEquiv C)) := by
      intro u₁ u₂ hu hx₁ hx₂
      subst hu
      simp [eqToHom_trans]
    exact hEqU hU.symm
      (ConcreteCategory.congr_hom (congr_app (sectionVertexMap_comp σ) (op ⦋0⦌)) s)
      ((ConcreteCategory.congr_hom (congr_app (pullback.condition (f := pB)
        (g := SSet.const (catInfinity.vertexEquiv.symm C))) (op ⦋0⦌)) v₀).trans
        (by simp [SSet.const_app]))
  rw [hFun σ₁, hFun σ₂]
  exact FiniteLimitColimit.catEdgeFunctor_homotopy
    (by rw [← LeanFormalizations.Quasicategories.cylinderMappingFiberComponentsEquiv_mk,
      ← LeanFormalizations.Quasicategories.cylinderMappingFiberComponentsEquiv_mk, hMap])

set_option maxHeartbeats 400000 in
/-- The selected subcomplex `E' ⊆ pullback pB (D ≫ rTop.ι)` of stage functors homotopic to `b k`
projects to `K` by a trivial Kan fibration whenever each `b k` is subterminal in `Fun(B, C_k)`. -/
private theorem trivialKanFibrations_selectedPullback {K : SSet.{u + 2}}
    {D : K ⟶ (rTop.{u} : SSet.{u + 2})} (B : SmallQuasicategory.{u + 1})
    (b : ∀ k : K _⦋0⦌, B.1 ⟶ vertexCarrier (D.app (op ⦋0⦌) k).1)
    (hb_sub : ∀ k : K _⦋0⦌,
      let : (vertexCarrier (D.app (op ⦋0⦌) k).1).Quasicategory :=
        (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k)).quasicategory
      IsTruncatedObject (-1) (functionSpaceVertexEquiv B.1 _ (b k)))
    (hb_compat : ∀ {k₀ k₁ : K _⦋0⦌} (α : Edge k₀ k₁),
      AreHomotopic (b k₀ ≫ ToposShape.edgePushforward (α.map D)) (b k₁)) :
    let vB := catInfinity.vertexEquiv.symm B
    let pB := simplicialUndercategoryProjection (SSet.const vB :
      (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    let E := pullback pB (D ≫ rTop.{u}.ι)
    let π : E ⟶ K := pullback.snd pB (D ≫ rTop.{u}.ι)
    let hCond : ∀ v : E _⦋0⦌,
        pB.app (op ⦋0⦌) ((pullback.fst pB (D ≫ rTop.{u}.ι)).app (op ⦋0⦌) v) =
          (D.app (op ⦋0⦌) (π.app (op ⦋0⦌) v)).1 := fun v ↦
      ConcreteCategory.congr_hom (congr_app (pullback.condition (f := pB) (g := D ≫ rTop.{u}.ι))
        (op ⦋0⦌)) v
    let PE : E _⦋0⦌ → Prop := fun v ↦
      AreHomotopic
        (undercategoryFunctor B ((pullback.fst pB (D ≫ rTop.{u}.ι)).app (op ⦋0⦌) v) ≫
          eqToHom (congrArg vertexCarrier (hCond v)))
        (b (π.app (op ⦋0⦌) v))
    trivialKanFibrations ((forwardClosedSubcomplex PE).ι ≫ π) := by
  intro vB pB E π hCond PE
  have hpB_lf : IsLeftFibration pB :=
    isLeftFibration_simplicialUndercategoryProjection (SSet.const vB)
  have hπ_lf : IsLeftFibration π :=
    (isLeftFibration_iff_leftFibrations π).2
      (LeanFormalizations.Quasicategories.leftFibrations.of_isPullback
        (IsPullback.of_hasPullback pB (D ≫ rTop.{u}.ι))
        ((isLeftFibration_iff_leftFibrations pB).1 hpB_lf))
  have hPE_closed : ∀ {v₀ v₁ : E _⦋0⦌}, Edge v₀ v₁ → PE v₀ → PE v₁ := by
    intro v₀ v₁ e hv₀
    let eU := e.map (pullback.fst pB (D ≫ rTop.{u}.ι))
    let α := e.map π
    have he_eq : (eU.map pB).edge = (α.map D).edge.1 := by
      dsimp only [eU, α]
      rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, Edge.map_edge]
      exact ConcreteCategory.congr_hom
        (congr_app (pullback.condition (f := pB) (g := D ≫ rTop.{u}.ι)) (op ⦋1⦌)) e.edge
    have hTrans := areHomotopic_undercategoryFunctor_edge B eU (α.map D)
      (hCond v₀) (hCond v₁) he_eq
    have hStep : AreHomotopic
        ((undercategoryFunctor B ((pullback.fst pB (D ≫ rTop.{u}.ι)).app (op ⦋0⦌) v₀) ≫
          eqToHom (congrArg vertexCarrier (hCond v₀))) ≫ ToposShape.edgePushforward (α.map D))
        (b (π.app (op ⦋0⦌) v₀) ≫ ToposShape.edgePushforward (α.map D)) :=
      hv₀.comp_right _
    exact hTrans.trans (hStep.trans (hb_compat α))
  let E' := forwardClosedSubcomplex PE
  have hE'_lf : IsLeftFibration (E'.ι ≫ π) :=
    isLeftFibration_forwardClosedSubcomplex π hπ_lf PE hPE_closed
  refine trivialKanFibrations_of_isLeftFibration_of_contractibleFibers (E'.ι ≫ π) hE'_lf fun t ↦ ?_
  obtain ⟨k, rfl⟩ := SSet.yonedaEquiv.symm.surjective t
  rw [SSet.yonedaEquiv_symm_zero]
  let y := (D.app (op ⦋0⦌) k).1
  let C : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv y
  have hyC : catInfinity.vertexEquiv.symm C = y := Equiv.symm_apply_apply _ _
  let : C.1.Quasicategory := C.2
  let bk : B.1 ⟶ C.1 := b k
  have hbk_sub : IsTruncatedObject (-1) (functionSpaceVertexEquiv B.1 C.1 bk) := hb_sub k
  let Pk : (B.1 ⟶ C.1) → Prop := fun f ↦ AreHomotopic f bk
  let hPk : ∀ {f g}, AreHomotopic f g → (Pk f ↔ Pk g) := fun h ↦
    ⟨fun hf ↦ h.symm.trans hf, fun hg ↦ h.trans hg⟩
  let Qk : π₀ (leftMappingSpace vB (catInfinity.vertexEquiv.symm C)) → Prop :=
    fun c ↦ FiniteLimitColimit.catCylinderComponentPredicate B C Pk hPk
      (mapπ₀ (leftMappingSpaceToCylinderFiber _ _) c)
  have hContrQ : HasSimplicialHomotopyInverse
      (terminal.from (LeanFormalizations.Quasicategories.componentSubcomplex Qk : SSet.{u + 2})) :=
    hasSimplicialHomotopyInverse_terminal_leftMappingSpace_subterminal B C bk hbk_sub
  have hPaste : IsPullback
      (pullback.fst π (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ K) ≫ pullback.fst pB (D ≫ rTop.{u}.ι))
      (pullback.snd π (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ K)) pB
      (SSet.const (catInfinity.vertexEquiv.symm C) : (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) := by
    have hDk : (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ K) ≫ (D ≫ rTop.{u}.ι) =
        SSet.const (catInfinity.vertexEquiv.symm C) := by
      rw [SSet.const_comp, hyC]; rfl
    rw [← hDk]
    exact (IsPullback.of_hasPullback π (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ K)).paste_horiz
      (IsPullback.of_hasPullback pB (D ≫ rTop.{u}.ι))
  let eBig : pullback π (SSet.const k) ≅ leftMappingSpace vB (catInfinity.vertexEquiv.symm C) :=
    hPaste.isoPullback ≪≫
      simplicialUndercategoryPointFiberIsoLeftMappingSpace vB (catInfinity.vertexEquiv.symm C)
  have hPredIff : ∀ z : (pullback π (SSet.const k)) _⦋0⦌,
      PE ((pullback.fst π (SSet.const k)).app (op ⦋0⦌) z) ↔
        Qk (π₀.mk (eBig.hom.app (op ⦋0⦌) z)) := by
    intro z
    let v₀ := (hPaste.isoPullback.hom).app (op ⦋0⦌) z
    have hAgree := undercategoryFunctor_eq_catEdgeFunctor_leftMappingSpace B C v₀
    dsimp only [Qk, eBig, Iso.trans_hom, NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [mapπ₀_mk, FiniteLimitColimit.catCylinderComponentPredicate_mk]
    dsimp only [Pk, bk, PE]
    have hFstEq : (pullback.fst pB (SSet.const (catInfinity.vertexEquiv.symm C))).app (op ⦋0⦌) v₀ =
        (pullback.fst pB (D ≫ rTop.{u}.ι)).app (op ⦋0⦌)
          ((pullback.fst π (SSet.const k)).app (op ⦋0⦌) z) :=
      ConcreteCategory.congr_hom (congr_app hPaste.isoPullback_hom_fst (op ⦋0⦌)) z
    have hkEq : π.app (op ⦋0⦌) ((pullback.fst π (SSet.const k)).app (op ⦋0⦌) z) = k := by
      have h := ConcreteCategory.congr_hom
        (congr_app (pullback.condition (f := π) (g := SSet.const k)) (op ⦋0⦌)) z
      exact h.trans (by simp [SSet.const_app])
    rw [types_comp_apply]
    change AreHomotopic _ _ ↔ AreHomotopic
      (FiniteLimitColimit.catEdgeFunctor
        (cylinderMappingFiberVertexEquiv vB (catInfinity.vertexEquiv.symm C)
          ((leftMappingSpaceToCylinderFiber vB (catInfinity.vertexEquiv.symm C)).app (op ⦋0⦌)
            ((simplicialUndercategoryPointFiberIsoLeftMappingSpace vB
              (catInfinity.vertexEquiv.symm C)).hom.app (op ⦋0⦌) v₀)))) (b k)
    rw [← hAgree]
    have hFunEq :
        undercategoryFunctor B ((pullback.fst pB (D ≫ rTop.{u}.ι)).app (op ⦋0⦌)
          ((pullback.fst π (SSet.const k)).app (op ⦋0⦌) z)) ≫
          eqToHom (congrArg vertexCarrier (hCond ((pullback.fst π (SSet.const k)).app (op ⦋0⦌) z))) =
        (undercategoryFunctor B ((pullback.fst pB (SSet.const (catInfinity.vertexEquiv.symm C))).app (op ⦋0⦌) v₀) ≫
          eqToHom (congrArg vertexCarrier (by
            have h := ConcreteCategory.congr_hom (congr_app (pullback.condition (f := pB)
              (g := SSet.const (catInfinity.vertexEquiv.symm C))) (op ⦋0⦌)) v₀
            exact h.trans (by simp [SSet.const_app]))) ≫
          eqToHom (congrArg Subtype.val (Equiv.apply_symm_apply catInfinity.vertexEquiv C))) ≫
          eqToHom (congrArg (fun j : K _⦋0⦌ ↦ vertexCarrier (D.app (op ⦋0⦌) j).1) hkEq.symm) := by
      have hp1 : pB.app (op ⦋0⦌)
          ((pullback.fst pB (SSet.const (catInfinity.vertexEquiv.symm C))).app (op ⦋0⦌) v₀) =
          catInfinity.vertexEquiv.symm C :=
        (ConcreteCategory.congr_hom (congr_app (pullback.condition (f := pB)
          (g := SSet.const (catInfinity.vertexEquiv.symm C))) (op ⦋0⦌)) v₀).trans
          (by simp [SSet.const_app])
      have hStep : ∀ {u₁ u₂} (hu : u₁ = u₂) {x₁ x₂ : largeCatInfinity.{u} _⦋0⦌}
          (hx₁ : pB.app (op ⦋0⦌) u₁ = x₁) (hx₂ : pB.app (op ⦋0⦌) u₂ = x₂)
          (hxx : x₂ = x₁),
          undercategoryFunctor B u₁ ≫ eqToHom (congrArg vertexCarrier hx₁) =
          (undercategoryFunctor B u₂ ≫ eqToHom (congrArg vertexCarrier hx₂)) ≫
            eqToHom (congrArg vertexCarrier hxx) := by
        intro u₁ u₂ hu x₁ x₂ hx₁ hx₂ hxx
        subst hu hx₁ hx₂
        simp
      have hxx : catInfinity.vertexEquiv.symm C =
          (D.app (op ⦋0⦌) (π.app (op ⦋0⦌) ((pullback.fst π (SSet.const k)).app (op ⦋0⦌) z))).1 := by
        rw [hyC, hkEq]
      rw [hStep hFstEq.symm (hCond _) hp1 hxx]
      simp [eqToHom_trans]
    rw [hFunEq]
    have hTr : ∀ {k₁ k₂ : K _⦋0⦌} (hk : k₁ = k₂)
        (f : B.1 ⟶ vertexCarrier (D.app (op ⦋0⦌) k₂).1),
        AreHomotopic (f ≫ eqToHom (congrArg (fun j ↦ vertexCarrier (D.app (op ⦋0⦌) j).1) hk.symm))
          (b k₁) ↔ AreHomotopic f (b k₂) := by
      rintro k₁ _ rfl f; simp
    exact hTr hkEq _
  let ιFib : pullback (E'.ι ≫ π) (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ K) ⟶
      pullback π (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ K) :=
    pullback.lift (pullback.fst (E'.ι ≫ π) (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ K) ≫ E'.ι)
      (pullback.snd (E'.ι ≫ π) (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ K))
      (by rw [Category.assoc, pullback.condition])
  have hRange_le : Subcomplex.range (ιFib ≫ eBig.hom) ≤
      LeanFormalizations.Quasicategories.componentSubcomplex Qk := by
    rintro d _ ⟨s, rfl⟩
    rw [LeanFormalizations.Quasicategories.mem_componentSubcomplex_iff Qk _
      (SimplexCategory.const ⦋0⦌ d.unop 0)]
    have hnat : (leftMappingSpace vB (catInfinity.vertexEquiv.symm C)).map
        (SimplexCategory.const ⦋0⦌ d.unop 0).op ((ιFib ≫ eBig.hom).app d s) =
        eBig.hom.app (op ⦋0⦌) ((pullback π (SSet.const k)).map
          (SimplexCategory.const ⦋0⦌ d.unop 0).op (ιFib.app d s)) := by
      rw [NatTrans.comp_app, types_comp_apply, ← NatTrans.naturality_apply]
    rw [hnat, ← hPredIff]
    have hsE' := ((pullback.fst (E'.ι ≫ π) (SSet.const k)).app d s).2
      (SimplexCategory.const ⦋0⦌ d.unop 0)
    have hEqV : (pullback.fst π (SSet.const k)).app (op ⦋0⦌)
        ((pullback π (SSet.const k)).map (SimplexCategory.const ⦋0⦌ d.unop 0).op (ιFib.app d s)) =
        E.map (SimplexCategory.const ⦋0⦌ d.unop 0).op
          (((pullback.fst (E'.ι ≫ π) (SSet.const k)).app d s).1) := by
      have hFst : ιFib ≫ pullback.fst π (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ K) =
          pullback.fst (E'.ι ≫ π) (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ K) ≫ E'.ι :=
        pullback.lift_fst _ _ _
      rw [NatTrans.naturality_apply (pullback.fst π (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ K))]
      exact congrArg (E.map (SimplexCategory.const ⦋0⦌ d.unop 0).op)
        (ConcreteCategory.congr_hom (congr_app hFst d) s)
    rw [hEqV]
    exact hsE'
  let toQ : pullback (E'.ι ≫ π) (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ K) ⟶
      (LeanFormalizations.Quasicategories.componentSubcomplex Qk : SSet.{u + 2}) :=
    Subcomplex.lift (ιFib ≫ eBig.hom) hRange_le
  have hRange_inv : Subcomplex.range
      ((LeanFormalizations.Quasicategories.componentSubcomplex Qk).ι ≫ eBig.inv ≫
        pullback.fst π (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ K)) ≤ E' := by
    rintro d _ ⟨s, rfl⟩ i
    change PE (E.map i.op (((pullback.fst π (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ K)).app d)
      (eBig.inv.app d s.1)))
    rw [← NatTrans.naturality_apply, hPredIff]
    have hInvHom : eBig.hom.app (op ⦋0⦌)
        ((pullback π (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ K)).map i.op (eBig.inv.app d s.1)) =
        (leftMappingSpace vB (catInfinity.vertexEquiv.symm C)).map i.op s.1 := by
      rw [← NatTrans.naturality_apply]
      exact ConcreteCategory.congr_hom (congr_app eBig.inv_hom_id (op ⦋0⦌)) _
    rw [hInvHom]
    exact (LeanFormalizations.Quasicategories.mem_componentSubcomplex_iff Qk s.1 i).1 s.2
  let fromQ : (LeanFormalizations.Quasicategories.componentSubcomplex Qk : SSet.{u + 2}) ⟶
      pullback (E'.ι ≫ π) (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ K) :=
    pullback.lift
      (Subcomplex.lift ((LeanFormalizations.Quasicategories.componentSubcomplex Qk).ι ≫ eBig.inv ≫
        pullback.fst π (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ K)) hRange_inv)
      ((LeanFormalizations.Quasicategories.componentSubcomplex Qk).ι ≫ eBig.inv ≫
        pullback.snd π (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ K))
      (by
        simp only [Category.assoc, Subcomplex.lift_ι_assoc, pullback.condition])
  let eFib : pullback (E'.ι ≫ π) (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ K) ≅
      (LeanFormalizations.Quasicategories.componentSubcomplex Qk : SSet.{u + 2}) :=
    { hom := toQ
      inv := fromQ
      hom_inv_id := by
        apply pullback.hom_ext
        · apply (cancel_mono E'.ι).1
          simp only [toQ, fromQ, ιFib, Category.assoc, pullback.lift_fst,
            Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, eBig.hom_inv_id_assoc, Category.id_comp]
        · simp only [toQ, fromQ, ιFib, Category.assoc, pullback.lift_snd,
            Subcomplex.lift_ι_assoc, eBig.hom_inv_id_assoc, Category.id_comp]
      inv_hom_id := by
        apply (cancel_mono (LeanFormalizations.Quasicategories.componentSubcomplex Qk).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp, ← Category.assoc]
        have h1 : fromQ ≫ ιFib =
            (LeanFormalizations.Quasicategories.componentSubcomplex Qk).ι ≫ eBig.inv := by
          apply pullback.hom_ext
          · simp only [fromQ, ιFib, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
              Subcomplex.lift_ι]
          · simp only [fromQ, ιFib, Category.assoc, pullback.lift_snd]
        rw [h1, Category.assoc, eBig.inv_hom_id, Category.comp_id] }
  have hEqTerm : eFib.hom ≫
      terminal.from (LeanFormalizations.Quasicategories.componentSubcomplex Qk : SSet.{u + 2}) =
      terminal.from (pullback (E'.ι ≫ π) (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ K)) :=
    terminalIsTerminal.hom_ext _ _
  rw [← hEqTerm]
  have : (Δ[0] : SSet.{u + 2}).KanComplex :=
    (kanComplex_iff_hornFilling _).2 fun _ _ _ ↦
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have : (pullback (E'.ι ≫ π) (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ K)).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pullback_of_leftFibrations (E'.ι ≫ π)
      ((isLeftFibration_iff_leftFibrations _).1 hE'_lf)
      (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ K)
  have : (leftMappingSpace vB (catInfinity.vertexEquiv.symm C)).KanComplex :=
    leftMappingSpace_kanComplex _ _
  have : (LeanFormalizations.Quasicategories.componentSubcomplex Qk : SSet.{u + 2}).KanComplex :=
    LeanFormalizations.Quasicategories.componentSubcomplex_kanComplex Qk
  have : (⊤_ SSet.{u + 2}).KanComplex :=
    (kanComplex_iff_hornFilling _).2 fun _ _ _ ↦ ⟨terminal.from _, terminal.hom_ext _ _⟩
  have : IsIso eFib.hom := ⟨eFib.inv, eFib.hom_inv_id, eFib.inv_hom_id⟩
  have h1 : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map eFib.hom) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_of_isIso eFib.hom)
  have h2 : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      (terminal.from (LeanFormalizations.Quasicategories.componentSubcomplex Qk : SSet.{u + 2}))) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hContrQ
  exact (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (by rw [Functor.map_comp]; infer_instance)

private theorem coneSection_leg_areHomotopic {K : SSet.{u + 2}}
    {D : K ⟶ (rTop.{u} : SSet.{u + 2})} (P : CofilteredRTopLimitCone D)
    (B : SmallQuasicategory.{u + 1})
    (τ : (sectionSpace (simplicialUndercategoryProjection
      (SSet.const (catInfinity.vertexEquiv.symm B) :
        (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})) (P.cone ≫ rTop.{u}.ι)) _⦋0⦌)
    (k : K _⦋0⦌) :
    let vB := catInfinity.vertexEquiv.symm B
    let pB := simplicialUndercategoryProjection (SSet.const vB :
      (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    have hBaseEq : simplicialLeftConeDiagram.app K ≫ P.cone ≫ rTop.{u}.ι = D ≫ rTop.{u}.ι := by
      rw [← Category.assoc, P.cone_base]
    have huApex : pB.app (op ⦋0⦌) ((sectionVertexMap τ).app (op ⦋0⦌)
        (simplicialLeftConeVertex K)) = P.apex.1 :=
      (ConcreteCategory.congr_hom (congr_app (sectionVertexMap_comp τ) (op ⦋0⦌))
        (simplicialLeftConeVertex K)).trans (by
          change (P.cone.app (op ⦋0⦌) (simplicialLeftConeVertex K)).1 = P.apex.1
          rw [← P.apex_eq_app])
    have huk : pB.app (op ⦋0⦌) ((sectionVertexMap τ).app (op ⦋0⦌)
        ((simplicialLeftConeDiagram.app K).app (op ⦋0⦌) k)) = (D.app (op ⦋0⦌) k).1 :=
      (ConcreteCategory.congr_hom (congr_app (sectionVertexMap_comp τ) (op ⦋0⦌))
        ((simplicialLeftConeDiagram.app K).app (op ⦋0⦌) k)).trans
        (ConcreteCategory.congr_hom (congr_app hBaseEq (op ⦋0⦌)) k)
    AreHomotopic
      (undercategoryFunctor B ((sectionVertexMap τ).app (op ⦋0⦌)
        ((simplicialLeftConeDiagram.app K).app (op ⦋0⦌) k)) ≫ eqToHom (congrArg vertexCarrier huk))
      ((undercategoryFunctor B ((sectionVertexMap τ).app (op ⦋0⦌) (simplicialLeftConeVertex K)) ≫
        eqToHom (congrArg vertexCarrier huApex)) ≫ ToposShape.edgePushforward (P.leg k)) := by
  intro vB pB hBaseEq huApex huk
  let legEdge : Edge (simplicialLeftConeVertex K)
      ((simplicialLeftConeDiagram.app K).app (op ⦋0⦌) k) :=
    Edge.mk (SSet.yonedaEquiv (simplicialLeftConeLeg k))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, simplicialLeftConeLeg_source]
        rfl)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, simplicialLeftConeLeg_target, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const]
        rfl)
  refine areHomotopic_undercategoryFunctor_edge B (legEdge.map (sectionVertexMap τ)) (P.leg k)
    huApex huk ?_
  rw [Edge.map_edge, Edge.map_edge]
  have h := ConcreteCategory.congr_hom (congr_app (sectionVertexMap_comp τ) (op ⦋1⦌)) legEdge.edge
  change pB.app (op ⦋1⦌) ((sectionVertexMap τ).app (op ⦋1⦌) legEdge.edge) =
    (P.cone ≫ rTop.{u}.ι).app (op ⦋1⦌) legEdge.edge at h
  rw [h]
  change (P.cone ≫ rTop.{u}.ι).app (op ⦋1⦌) (SSet.yonedaEquiv (simplicialLeftConeLeg k)) =
    (P.leg k).edge.1
  rw [← SSet.yonedaEquiv_comp, ← Category.assoc]
  rfl

set_option maxHeartbeats 1200000 in
/-- **Simultaneous lifting for preserved `RTop` limit cones.** -/
private theorem exists_lift_of_preservedLimitCone {K : SSet.{u + 2}}
    {D : K ⟶ (rTop.{u} : SSet.{u + 2})} (P : CofilteredRTopLimitCone D)
    (B : SmallQuasicategory.{u + 1})
    (b : ∀ k : K _⦋0⦌, B.1 ⟶ vertexCarrier (D.app (op ⦋0⦌) k).1)
    (hb_sub : ∀ k : K _⦋0⦌,
      let : (vertexCarrier (D.app (op ⦋0⦌) k).1).Quasicategory :=
        (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k)).quasicategory
      IsTruncatedObject (-1) (functionSpaceVertexEquiv B.1 _ (b k)))
    (hb_compat : ∀ {k₀ k₁ : K _⦋0⦌} (α : Edge k₀ k₁),
      AreHomotopic (b k₀ ≫ ToposShape.edgePushforward (α.map D)) (b k₁)) :
    ∃ f : B.1 ⟶ vertexCarrier P.apex.1,
      ∀ k : K _⦋0⦌, AreHomotopic (f ≫ ToposShape.edgePushforward (P.leg k)) (b k) := by
  let vB := catInfinity.vertexEquiv.symm B
  let pB := simplicialUndercategoryProjection (SSet.const vB :
    (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
  have hpB_lf : IsLeftFibration pB :=
    isLeftFibration_simplicialUndercategoryProjection (SSet.const vB)
  let E := pullback pB (D ≫ rTop.{u}.ι)
  let π : E ⟶ K := pullback.snd pB (D ≫ rTop.{u}.ι)
  let hCond : ∀ v : E _⦋0⦌,
      pB.app (op ⦋0⦌) ((pullback.fst pB (D ≫ rTop.{u}.ι)).app (op ⦋0⦌) v) =
        (D.app (op ⦋0⦌) (π.app (op ⦋0⦌) v)).1 := fun v ↦
    ConcreteCategory.congr_hom (congr_app (pullback.condition (f := pB) (g := D ≫ rTop.{u}.ι))
      (op ⦋0⦌)) v
  let PE : E _⦋0⦌ → Prop := fun v ↦
    AreHomotopic
      (undercategoryFunctor B ((pullback.fst pB (D ≫ rTop.{u}.ι)).app (op ⦋0⦌) v) ≫
        eqToHom (congrArg vertexCarrier (hCond v)))
      (b (π.app (op ⦋0⦌) v))
  let E' := forwardClosedSubcomplex PE
  have hE'_triv : trivialKanFibrations (E'.ι ≫ π) :=
    trivialKanFibrations_selectedPullback B b hb_sub hb_compat
  have hInitMono : Mono (initial.to K) := by
    have hEq : initial.to K = (initialIsInitial.uniqueUpToIso (Subcomplex.isInitialBot (X := K))).hom ≫
        (⊥ : K.Subcomplex).ι := initialIsInitial.hom_ext _ _
    rw [hEq]
    exact mono_comp _ _
  have hInitLift : HasLiftingProperty (initial.to K) (E'.ι ≫ π) :=
    (trivialKanFibrations_eq_rlp_monomorphisms ▸ hE'_triv) (initial.to K) (by
      rw [monomorphisms.iff]; exact hInitMono)
  have sqInit : CommSq (initial.to (E' : SSet.{u + 2})) (initial.to K) (E'.ι ≫ π) (𝟙 K) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let σ' : K ⟶ (E' : SSet.{u + 2}) := sqInit.lift
  have hσ' : σ' ≫ E'.ι ≫ π = 𝟙 K := sqInit.fac_right
  let vσ : (sectionSpace pB (D ≫ rTop.{u}.ι)) _⦋0⦌ :=
    SSet.yonedaEquiv ((sectionSpaceHomEquiv pB (D ≫ rTop.{u}.ι) (Δ[0] : SSet.{u + 2})).symm
      ⟨CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u + 2}) ≫
        σ' ≫ E'.ι ≫ pullback.fst pB (D ≫ rTop.{u}.ι),
        by rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition,
          ← Category.assoc E'.ι, ← Category.assoc σ', hσ', Category.id_comp]⟩)
  let qC : simplicialLeftCone K ⟶ largeCatInfinity.{u} := P.cone ≫ rTop.{u}.ι
  have hBaseEq : simplicialLeftConeDiagram.app K ≫ qC = D ≫ rTop.{u}.ι := by
    dsimp only [qC]; rw [← Category.assoc, P.cone_base]
  let sRestr := sectionSpaceRestriction (simplicialLeftConeDiagram.app K) pB qC
  let eBase : sectionSpace pB (simplicialLeftConeDiagram.app K ≫ qC) ≅
      sectionSpace pB (D ≫ rTop.{u}.ι) :=
    pullback.congrHom rfl (congrArg LeanFormalizations.Quasicategories.functionSpaceDiagramPoint hBaseEq)
  have hLimSec : HasSimplicialHomotopyInverse sRestr :=
    (isLimitDiagram_iff_representableSectionRestriction qC).1 P.isLimitInCatInfinity vB
  have hBij : Function.Bijective (mapπ₀ sRestr) := by
    have : (sectionSpace pB qC).KanComplex :=
      LeanFormalizations.Quasicategories.kanComplex_sectionSpace_left
        ((isLeftFibration_iff_leftFibrations pB).1 hpB_lf) qC
    have : (sectionSpace pB (simplicialLeftConeDiagram.app K ≫ qC)).KanComplex :=
      LeanFormalizations.Quasicategories.kanComplex_sectionSpace_left
        ((isLeftFibration_iff_leftFibrations pB).1 hpB_lf) _
    exact bijective_mapπ₀_of_localized_isIso LeanFormalizations.Quasicategories.toKanHomotopyCategory
      sRestr
      ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hLimSec)
  obtain ⟨mτ, hmτ⟩ := hBij.2 (π₀.mk (eBase.inv.app (op ⦋0⦌) vσ))
  obtain ⟨τ, rfl⟩ := π₀.mk_surjective mτ
  rw [mapπ₀_mk] at hmτ
  have huApex : pB.app (op ⦋0⦌) ((sectionVertexMap τ).app (op ⦋0⦌)
      (simplicialLeftConeVertex K)) = P.apex.1 :=
    (ConcreteCategory.congr_hom (congr_app (sectionVertexMap_comp τ) (op ⦋0⦌))
      (simplicialLeftConeVertex K)).trans (by
        change (P.cone.app (op ⦋0⦌) (simplicialLeftConeVertex K)).1 = P.apex.1
        rw [← P.apex_eq_app])
  refine ⟨undercategoryFunctor B ((sectionVertexMap τ).app (op ⦋0⦌) (simplicialLeftConeVertex K)) ≫
    eqToHom (congrArg vertexCarrier huApex), fun k ↦ ?_⟩
  have hLeg : AreHomotopic
      (undercategoryFunctor B ((sectionVertexMap τ).app (op ⦋0⦌)
        ((simplicialLeftConeDiagram.app K).app (op ⦋0⦌) k)) ≫
        eqToHom (congrArg vertexCarrier
          ((ConcreteCategory.congr_hom (congr_app (sectionVertexMap_comp τ) (op ⦋0⦌))
            ((simplicialLeftConeDiagram.app K).app (op ⦋0⦌) k)).trans
            (ConcreteCategory.congr_hom (congr_app hBaseEq (op ⦋0⦌)) k))))
      ((undercategoryFunctor B ((sectionVertexMap τ).app (op ⦋0⦌) (simplicialLeftConeVertex K)) ≫
        eqToHom (congrArg vertexCarrier huApex)) ≫ ToposShape.edgePushforward (P.leg k)) :=
    coneSection_leg_areHomotopic P B τ k
  have hRestrComp : π₀.mk ((sRestr ≫ eBase.hom).app (op ⦋0⦌) τ) = π₀.mk vσ := by
    have h := congrArg (mapπ₀ eBase.hom) hmτ
    rw [mapπ₀_mk, mapπ₀_mk] at h
    change π₀.mk ((sRestr ≫ eBase.hom).app (op ⦋0⦌) τ) =
      π₀.mk (eBase.hom.app (op ⦋0⦌) (eBase.inv.app (op ⦋0⦌) vσ)) at h
    have hInv : eBase.hom.app (op ⦋0⦌) (eBase.inv.app (op ⦋0⦌) vσ) = vσ :=
      ConcreteCategory.congr_hom (congr_app eBase.inv_hom_id (op ⦋0⦌)) vσ
    rw [hInv] at h
    exact h
  have hSame := sectionVertexMap_functor_of_same_pi0 B D hRestrComp k
  have hVal1 : (sectionVertexMap ((sRestr ≫ eBase.hom).app (op ⦋0⦌) τ)).app (op ⦋0⦌) k =
      (sectionVertexMap τ).app (op ⦋0⦌) ((simplicialLeftConeDiagram.app K).app (op ⦋0⦌) k) :=
    ConcreteCategory.congr_hom
      (congr_app (sectionVertexMap_sectionSpaceRestriction (simplicialLeftConeDiagram.app K) hBaseEq τ)
        (op ⦋0⦌)) k
  have hVal2 : (sectionVertexMap vσ).app (op ⦋0⦌) k =
      (pullback.fst pB (D ≫ rTop.{u}.ι)).app (op ⦋0⦌) ((σ'.app (op ⦋0⦌) k).1) := by
    have hMapEq : sectionVertexMap vσ = σ' ≫ E'.ι ≫ pullback.fst pB (D ≫ rTop.{u}.ι) := by
      dsimp only [sectionVertexMap, vσ]
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, ← Category.assoc,
        CartesianMonoidalCategory.lift_fst, Category.id_comp]
    exact ConcreteCategory.congr_hom (congr_app hMapEq (op ⦋0⦌)) k
  have hσ'k : PE ((σ'.app (op ⦋0⦌) k).1) := by
    have hp := (σ'.app (op ⦋0⦌) k).2 (𝟙 ⦋0⦌)
    simpa using hp
  have hπk : π.app (op ⦋0⦌) ((σ'.app (op ⦋0⦌) k).1) = k :=
    ConcreteCategory.congr_hom (congr_app hσ' (op ⦋0⦌)) k
  have hPEk : AreHomotopic
      (undercategoryFunctor B ((pullback.fst pB (D ≫ rTop.{u}.ι)).app (op ⦋0⦌) ((σ'.app (op ⦋0⦌) k).1)) ≫
        eqToHom (congrArg vertexCarrier (by rw [hCond, hπk]))) (b k) := by
    dsimp only [PE] at hσ'k
    have hTr : ∀ {k₁ k₂ : K _⦋0⦌} (hk : k₁ = k₂)
        (u : (simplicialUndercategory (SSet.const vB : (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})) _⦋0⦌)
        (h₁ : pB.app (op ⦋0⦌) u = (D.app (op ⦋0⦌) k₁).1)
        (h₂ : pB.app (op ⦋0⦌) u = (D.app (op ⦋0⦌) k₂).1),
        AreHomotopic (undercategoryFunctor B u ≫ eqToHom (congrArg vertexCarrier h₁)) (b k₁) →
        AreHomotopic (undercategoryFunctor B u ≫ eqToHom (congrArg vertexCarrier h₂)) (b k₂) := by
      rintro k₁ _ rfl u _ _ h; exact h
    exact hTr hπk ((pullback.fst pB (D ≫ rTop.{u}.ι)).app (op ⦋0⦌) ((σ'.app (op ⦋0⦌) k).1))
      (hCond ((σ'.app (op ⦋0⦌) k).1)) (by rw [hCond, hπk]) hσ'k
  have hEqU : ∀ {u₁ u₂} (hu : u₁ = u₂) (h₁ : pB.app (op ⦋0⦌) u₁ = (D.app (op ⦋0⦌) k).1)
      (h₂ : pB.app (op ⦋0⦌) u₂ = (D.app (op ⦋0⦌) k).1),
      undercategoryFunctor B u₁ ≫ eqToHom (congrArg vertexCarrier h₁) =
        undercategoryFunctor B u₂ ≫ eqToHom (congrArg vertexCarrier h₂) := by
    rintro u₁ _ rfl _ _; rfl
  have hMid : AreHomotopic
      (undercategoryFunctor B ((sectionVertexMap τ).app (op ⦋0⦌)
        ((simplicialLeftConeDiagram.app K).app (op ⦋0⦌) k)) ≫
        eqToHom (congrArg vertexCarrier
          ((ConcreteCategory.congr_hom (congr_app (sectionVertexMap_comp τ) (op ⦋0⦌))
            ((simplicialLeftConeDiagram.app K).app (op ⦋0⦌) k)).trans
            (ConcreteCategory.congr_hom (congr_app hBaseEq (op ⦋0⦌)) k))))
      (undercategoryFunctor B ((sectionVertexMap vσ).app (op ⦋0⦌) k) ≫
        eqToHom (congrArg vertexCarrier
          (ConcreteCategory.congr_hom (congr_app (sectionVertexMap_comp vσ) (op ⦋0⦌)) k))) := by
    rw [hEqU hVal1.symm
      ((ConcreteCategory.congr_hom (congr_app (sectionVertexMap_comp τ) (op ⦋0⦌))
        ((simplicialLeftConeDiagram.app K).app (op ⦋0⦌) k)).trans
        (ConcreteCategory.congr_hom (congr_app hBaseEq (op ⦋0⦌)) k))
      (ConcreteCategory.congr_hom (congr_app (sectionVertexMap_comp ((sRestr ≫ eBase.hom).app (op ⦋0⦌) τ))
        (op ⦋0⦌)) k)]
    exact hSame
  have hEnd : AreHomotopic
      (undercategoryFunctor B ((sectionVertexMap vσ).app (op ⦋0⦌) k) ≫
        eqToHom (congrArg vertexCarrier
          (ConcreteCategory.congr_hom (congr_app (sectionVertexMap_comp vσ) (op ⦋0⦌)) k)))
      (b k) := by
    rw [hEqU hVal2
      (ConcreteCategory.congr_hom (congr_app (sectionVertexMap_comp vσ) (op ⦋0⦌)) k)
      (by rw [hCond, hπk])]
    exact hPEk
  exact AreHomotopic.trans (AreHomotopic.symm hLeg) (AreHomotopic.trans hMid hEnd)

set_option maxHeartbeats 400000 in
/-- Lifting an apex functor `h : B ⟶ P.apex` to a cone section in `sectionSpace pB (P.cone ≫ rTop.ι)`
whose apex value is homotopic to `h`. -/
private theorem exists_coneSection_of_apexFunctor {K : SSet.{u + 2}}
    {D : K ⟶ (rTop.{u} : SSet.{u + 2})} (P : CofilteredRTopLimitCone D)
    (B : SmallQuasicategory.{u + 1}) (h : B.1 ⟶ vertexCarrier P.apex.1) :
    let vB := catInfinity.vertexEquiv.symm B
    let pB := simplicialUndercategoryProjection (SSet.const vB :
      (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    ∃ τ : (sectionSpace pB (P.cone ≫ rTop.{u}.ι)) _⦋0⦌,
      have huApex : pB.app (op ⦋0⦌) ((sectionVertexMap τ).app (op ⦋0⦌)
          (simplicialLeftConeVertex K)) = P.apex.1 :=
        (ConcreteCategory.congr_hom (congr_app (sectionVertexMap_comp τ) (op ⦋0⦌))
          (simplicialLeftConeVertex K)).trans (by
            change (P.cone.app (op ⦋0⦌) (simplicialLeftConeVertex K)).1 = P.apex.1
            rw [← P.apex_eq_app])
      AreHomotopic
        (undercategoryFunctor B ((sectionVertexMap τ).app (op ⦋0⦌) (simplicialLeftConeVertex K)) ≫
          eqToHom (congrArg vertexCarrier huApex)) h := by
  intro vB pB
  let qC : simplicialLeftCone K ⟶ largeCatInfinity.{u} := P.cone ≫ rTop.{u}.ι
  have hpB_lf : IsLeftFibration pB :=
    isLeftFibration_simplicialUndercategoryProjection (SSet.const vB)
  have hPtAnod : IsLeftAnodyne (simplicialLeftConePoint.app K) :=
    (isLeftAnodyne_iff_leftAnodyneExtensions _).2
      (LeanFormalizations.Quasicategories.leftAnodyneExtensions_simplicialJoinInl_point K)
  have hPtTriv : trivialKanFibrations
      (sectionSpaceRestriction (simplicialLeftConePoint.app K) pB qC) :=
    HigherToposTheory.RelativeHomotopySequence.trivialKanFibrations_sectionSpaceRestriction_leftAnodyne
      hPtAnod pB ((isLeftFibration_iff_leftFibrations pB).1 hpB_lf) qC
  let CA : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv P.apex.1
  have hApexEq : simplicialLeftConePoint.app K ≫ qC =
      SSet.const (catInfinity.vertexEquiv.symm CA) := by
    dsimp only [qC]
    rw [← Category.assoc, P.cone_point, SSet.const_comp, Equiv.symm_apply_apply]
    rfl
  let ePtA : sectionSpace pB (simplicialLeftConePoint.app K ≫ qC) ≅
      leftMappingSpace vB (catInfinity.vertexEquiv.symm CA) :=
    LeanFormalizations.Quasicategories.pointSectionSpaceIso pB _ ≪≫
      pullback.congrHom rfl hApexEq ≪≫
      simplicialUndercategoryPointFiberIsoLeftMappingSpace vB (catInfinity.vertexEquiv.symm CA)
  let eCyl := ((catInfinity.edgeEquiv.{u + 1} B CA).symm h).val
  let vCyl : (cylinderMappingFiber vB (catInfinity.vertexEquiv.symm CA)) _⦋0⦌ :=
    (cylinderMappingFiberVertexEquiv vB (catInfinity.vertexEquiv.symm CA)).symm
      (Edge.mk (SSet.yonedaEquiv eCyl)
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp]
          have h1 := ((catInfinity.edgeEquiv.{u + 1} B CA).symm h).2.1
          exact catInfinity.vertexEquiv.injective (h1.trans (Equiv.apply_symm_apply _ _).symm))
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp]
          have h0 := ((catInfinity.edgeEquiv.{u + 1} B CA).symm h).2.2
          exact catInfinity.vertexEquiv.injective (h0.trans (Equiv.apply_symm_apply _ _).symm)))
  have hSurjCyl : Function.Bijective
      (mapπ₀ (leftMappingSpaceToCylinderFiber vB (catInfinity.vertexEquiv.symm CA))) := by
    have : (leftMappingSpace vB (catInfinity.vertexEquiv.symm CA)).KanComplex :=
      leftMappingSpace_kanComplex _ _
    have : (cylinderMappingFiber vB (catInfinity.vertexEquiv.symm CA)).KanComplex :=
      cylinderMappingFiber_kanComplex _ _
    exact bijective_mapπ₀_of_localized_isIso
      LeanFormalizations.Quasicategories.toKanHomotopyCategory _
      ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2
        (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber _ _))
  obtain ⟨mw, hmw⟩ := hSurjCyl.2 (π₀.mk vCyl)
  obtain ⟨w, rfl⟩ := π₀.mk_surjective mw
  rw [mapπ₀_mk] at hmw
  let vPt : (sectionSpace pB (simplicialLeftConePoint.app K ≫ qC)) _⦋0⦌ :=
    ePtA.inv.app (op ⦋0⦌) w
  have hInitMono : Mono (initial.to (Δ[0] : SSet.{u + 2})) := by
    have hEq : initial.to (Δ[0] : SSet.{u + 2}) =
        (initialIsInitial.uniqueUpToIso (Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u + 2})))).hom ≫
          (⊥ : (Δ[0] : SSet.{u + 2}).Subcomplex).ι := initialIsInitial.hom_ext _ _
    rw [hEq]
    exact mono_comp _ _
  have hInitPt : HasLiftingProperty (initial.to (Δ[0] : SSet.{u + 2}))
      (sectionSpaceRestriction (simplicialLeftConePoint.app K) pB qC) :=
    (trivialKanFibrations_eq_rlp_monomorphisms ▸ hPtTriv) _ (by
      rw [monomorphisms.iff]; exact hInitMono)
  have sqPt : CommSq (initial.to _) (initial.to (Δ[0] : SSet.{u + 2}))
      (sectionSpaceRestriction (simplicialLeftConePoint.app K) pB qC)
      (SSet.yonedaEquiv.symm vPt) := ⟨initialIsInitial.hom_ext _ _⟩
  let τ : (sectionSpace pB qC) _⦋0⦌ := SSet.yonedaEquiv sqPt.lift
  have hτ_pt : (sectionSpaceRestriction (simplicialLeftConePoint.app K) pB qC).app
      (op ⦋0⦌) τ = vPt := by
    dsimp only [τ]
    rw [← SSet.yonedaEquiv_comp, sqPt.fac_right, Equiv.apply_symm_apply]
  refine ⟨τ, ?_⟩
  let evA := pointSectionEvaluation pB qC (simplicialLeftConePoint.app K)
  have hEvEq : (evA ≫ (pullback.congrHom rfl hApexEq).hom ≫
      (simplicialUndercategoryPointFiberIsoLeftMappingSpace vB
        (catInfinity.vertexEquiv.symm CA)).hom).app (op ⦋0⦌) τ = w := by
    change (ePtA.hom.app (op ⦋0⦌))
      ((sectionSpaceRestriction (simplicialLeftConePoint.app K) pB qC).app (op ⦋0⦌) τ) = w
    rw [hτ_pt]
    exact ConcreteCategory.congr_hom (congr_app ePtA.inv_hom_id (op ⦋0⦌)) w
  let v₀ := (evA ≫ (pullback.congrHom rfl hApexEq).hom).app (op ⦋0⦌) τ
  have hAg := undercategoryFunctor_eq_catEdgeFunctor_leftMappingSpace B CA v₀
  have hU : (pullback.fst pB (SSet.const (catInfinity.vertexEquiv.symm CA))).app (op ⦋0⦌) v₀ =
      (sectionVertexMap τ).app (op ⦋0⦌) (simplicialLeftConeVertex K) :=
    sectionVertexMap_pointFiber_fst (simplicialLeftConePoint.app K) hApexEq τ
  have huApex : pB.app (op ⦋0⦌) ((sectionVertexMap τ).app (op ⦋0⦌)
      (simplicialLeftConeVertex K)) = P.apex.1 :=
    (ConcreteCategory.congr_hom (congr_app (sectionVertexMap_comp τ) (op ⦋0⦌))
      (simplicialLeftConeVertex K)).trans (by
        change (P.cone.app (op ⦋0⦌) (simplicialLeftConeVertex K)).1 = P.apex.1
        rw [← P.apex_eq_app])
  have hFunW : undercategoryFunctor B ((sectionVertexMap τ).app (op ⦋0⦌) (simplicialLeftConeVertex K)) ≫
      eqToHom (congrArg vertexCarrier huApex) =
      FiniteLimitColimit.catEdgeFunctor
        (cylinderMappingFiberVertexEquiv vB (catInfinity.vertexEquiv.symm CA)
          ((leftMappingSpaceToCylinderFiber vB (catInfinity.vertexEquiv.symm CA)).app
            (op ⦋0⦌) w)) := by
    have hW : (simplicialUndercategoryPointFiberIsoLeftMappingSpace vB
        (catInfinity.vertexEquiv.symm CA)).hom.app (op ⦋0⦌) v₀ = w := hEvEq
    rw [← hW, ← hAg]
    have hEqU : ∀ {u₁ u₂} (hu : u₁ = u₂) (hx₁ : pB.app (op ⦋0⦌) u₁ = P.apex.1)
        (hx₂ : pB.app (op ⦋0⦌) u₂ = catInfinity.vertexEquiv.symm CA),
        undercategoryFunctor B u₁ ≫ eqToHom (congrArg vertexCarrier hx₁) =
          undercategoryFunctor B u₂ ≫ eqToHom (congrArg vertexCarrier hx₂) ≫
            eqToHom (congrArg Subtype.val (Equiv.apply_symm_apply catInfinity.vertexEquiv CA)) := by
      intro u₁ u₂ hu hx₁ hx₂
      subst hu
      simp [eqToHom_trans]
    exact hEqU hU.symm huApex
      ((ConcreteCategory.congr_hom (congr_app (pullback.condition (f := pB)
        (g := SSet.const (catInfinity.vertexEquiv.symm CA))) (op ⦋0⦌)) v₀).trans
        (by simp [SSet.const_app]))
  have hFunCyl : FiniteLimitColimit.catEdgeFunctor
      (cylinderMappingFiberVertexEquiv vB (catInfinity.vertexEquiv.symm CA) vCyl) = h := by
    dsimp only [vCyl]
    rw [Equiv.apply_symm_apply]
    apply (catInfinity.edgeEquiv.{u + 1} B CA).symm.injective
    apply Subtype.ext
    change ((catInfinity.edgeEquiv.{u + 1} B CA).symm
      (catInfinity.edgeEquiv.{u + 1} B CA ⟨SSet.yonedaEquiv.symm (SSet.yonedaEquiv eCyl), _⟩)).val =
      eCyl
    rw [Equiv.symm_apply_apply]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv eCyl
  have hRes : AreHomotopic
      (undercategoryFunctor B ((sectionVertexMap τ).app (op ⦋0⦌) (simplicialLeftConeVertex K)) ≫
        eqToHom (congrArg vertexCarrier huApex)) h := by
    rw [hFunW, ← hFunCyl]
    exact FiniteLimitColimit.catEdgeFunctor_homotopy
      (by rw [← LeanFormalizations.Quasicategories.cylinderMappingFiberComponentsEquiv_mk,
        ← LeanFormalizations.Quasicategories.cylinderMappingFiberComponentsEquiv_mk, hmw])
  exact hRes

set_option maxHeartbeats 1200000 in
/-- **Uniqueness up to homotopy for preserved `RTop` limit cones.** -/
private theorem areHomotopic_of_legs_of_preservedLimitCone {K : SSet.{u + 2}}
    {D : K ⟶ (rTop.{u} : SSet.{u + 2})} (P : CofilteredRTopLimitCone D)
    (B : SmallQuasicategory.{u + 1})
    (b : ∀ k : K _⦋0⦌, B.1 ⟶ vertexCarrier (D.app (op ⦋0⦌) k).1)
    (hb_sub : ∀ k : K _⦋0⦌,
      let : (vertexCarrier (D.app (op ⦋0⦌) k).1).Quasicategory :=
        (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k)).quasicategory
      IsTruncatedObject (-1) (functionSpaceVertexEquiv B.1 _ (b k)))
    (hb_compat : ∀ {k₀ k₁ : K _⦋0⦌} (α : Edge k₀ k₁),
      AreHomotopic (b k₀ ≫ ToposShape.edgePushforward (α.map D)) (b k₁))
    {f g : B.1 ⟶ vertexCarrier P.apex.1}
    (hf : ∀ k : K _⦋0⦌, AreHomotopic (f ≫ ToposShape.edgePushforward (P.leg k)) (b k))
    (hg : ∀ k : K _⦋0⦌, AreHomotopic (g ≫ ToposShape.edgePushforward (P.leg k)) (b k)) :
    AreHomotopic f g := by
  let vB := catInfinity.vertexEquiv.symm B
  let pB := simplicialUndercategoryProjection (SSet.const vB :
    (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
  have hpB_lf : IsLeftFibration pB :=
    isLeftFibration_simplicialUndercategoryProjection (SSet.const vB)
  let E := pullback pB (D ≫ rTop.{u}.ι)
  let π : E ⟶ K := pullback.snd pB (D ≫ rTop.{u}.ι)
  let hCond : ∀ v : E _⦋0⦌,
      pB.app (op ⦋0⦌) ((pullback.fst pB (D ≫ rTop.{u}.ι)).app (op ⦋0⦌) v) =
        (D.app (op ⦋0⦌) (π.app (op ⦋0⦌) v)).1 := fun v ↦
    ConcreteCategory.congr_hom (congr_app (pullback.condition (f := pB) (g := D ≫ rTop.{u}.ι))
      (op ⦋0⦌)) v
  let PE : E _⦋0⦌ → Prop := fun v ↦
    AreHomotopic
      (undercategoryFunctor B ((pullback.fst pB (D ≫ rTop.{u}.ι)).app (op ⦋0⦌) v) ≫
        eqToHom (congrArg vertexCarrier (hCond v)))
      (b (π.app (op ⦋0⦌) v))
  let E' := forwardClosedSubcomplex PE
  have hE'_triv : trivialKanFibrations (E'.ι ≫ π) :=
    trivialKanFibrations_selectedPullback B b hb_sub hb_compat
  let qC : simplicialLeftCone K ⟶ largeCatInfinity.{u} := P.cone ≫ rTop.{u}.ι
  have hBaseEq : simplicialLeftConeDiagram.app K ≫ qC = D ≫ rTop.{u}.ι := by
    dsimp only [qC]; rw [← Category.assoc, P.cone_base]
  let sRestr := sectionSpaceRestriction (simplicialLeftConeDiagram.app K) pB qC
  let eBase : sectionSpace pB (simplicialLeftConeDiagram.app K ≫ qC) ≅
      sectionSpace pB (D ≫ rTop.{u}.ι) :=
    pullback.congrHom rfl (congrArg LeanFormalizations.Quasicategories.functionSpaceDiagramPoint hBaseEq)
  have hLimSec : HasSimplicialHomotopyInverse sRestr :=
    (isLimitDiagram_iff_representableSectionRestriction qC).1 P.isLimitInCatInfinity vB
  let sectionToVertex (σ : K ⟶ E) (hσ : σ ≫ π = 𝟙 K) :
      (sectionSpace pB (D ≫ rTop.{u}.ι)) _⦋0⦌ :=
    SSet.yonedaEquiv ((sectionSpaceHomEquiv pB (D ≫ rTop.{u}.ι) (Δ[0] : SSet.{u + 2})).symm
      ⟨CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u + 2}) ≫ σ ≫ pullback.fst pB (D ≫ rTop.{u}.ι),
        by rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc σ,
          show σ ≫ π = 𝟙 K from hσ, Category.id_comp]⟩)
  obtain ⟨τf, hτf⟩ := exists_coneSection_of_apexFunctor P B f
  obtain ⟨τg, hτg⟩ := exists_coneSection_of_apexFunctor P B g
  have hFactorE' : ∀ (h : B.1 ⟶ vertexCarrier P.apex.1) (τ : (sectionSpace pB qC) _⦋0⦌),
      (∀ k : K _⦋0⦌, AreHomotopic (h ≫ ToposShape.edgePushforward (P.leg k)) (b k)) →
      (have huApex : pB.app (op ⦋0⦌) ((sectionVertexMap τ).app (op ⦋0⦌)
          (simplicialLeftConeVertex K)) = P.apex.1 :=
        (ConcreteCategory.congr_hom (congr_app (sectionVertexMap_comp τ) (op ⦋0⦌))
          (simplicialLeftConeVertex K)).trans (by
            change (P.cone.app (op ⦋0⦌) (simplicialLeftConeVertex K)).1 = P.apex.1
            rw [← P.apex_eq_app])
      AreHomotopic
        (undercategoryFunctor B ((sectionVertexMap τ).app (op ⦋0⦌) (simplicialLeftConeVertex K)) ≫
          eqToHom (congrArg vertexCarrier huApex)) h) →
      ∃ (σ' : K ⟶ (E' : SSet.{u + 2})) (hσ' : σ' ≫ E'.ι ≫ π = 𝟙 K),
        sectionToVertex (σ' ≫ E'.ι) (by rw [Category.assoc, hσ']) =
          (sRestr ≫ eBase.hom).app (op ⦋0⦌) τ := by
    intro h τ hh hτh
    let σE : K ⟶ E :=
      pullback.lift (simplicialLeftConeDiagram.app K ≫ sectionVertexMap τ) (𝟙 K)
        (by rw [Category.assoc, sectionVertexMap_comp, hBaseEq, Category.id_comp])
    have hσE_π : σE ≫ π = 𝟙 K := pullback.lift_snd _ _ _
    have hσE_fst : σE ≫ pullback.fst pB (D ≫ rTop.{u}.ι) =
        simplicialLeftConeDiagram.app K ≫ sectionVertexMap τ := pullback.lift_fst _ _ _
    have hRange : Subcomplex.range σE ≤ E' := by
      rintro d _ ⟨s, rfl⟩ i
      rw [← NatTrans.naturality_apply]
      let k : K _⦋0⦌ := K.map i.op s
      change PE (σE.app (op ⦋0⦌) k)
      dsimp only [PE]
      have hπk : π.app (op ⦋0⦌) (σE.app (op ⦋0⦌) k) = k :=
        ConcreteCategory.congr_hom (congr_app hσE_π (op ⦋0⦌)) k
      have hFstk : (pullback.fst pB (D ≫ rTop.{u}.ι)).app (op ⦋0⦌) (σE.app (op ⦋0⦌) k) =
          (sectionVertexMap τ).app (op ⦋0⦌) ((simplicialLeftConeDiagram.app K).app (op ⦋0⦌) k) :=
        ConcreteCategory.congr_hom (congr_app hσE_fst (op ⦋0⦌)) k
      have hLeg := coneSection_leg_areHomotopic P B τ k
      have hStep : AreHomotopic
          (undercategoryFunctor B ((sectionVertexMap τ).app (op ⦋0⦌)
            ((simplicialLeftConeDiagram.app K).app (op ⦋0⦌) k)) ≫
            eqToHom (congrArg vertexCarrier (by
              have h1 := ConcreteCategory.congr_hom (congr_app (sectionVertexMap_comp τ) (op ⦋0⦌))
                ((simplicialLeftConeDiagram.app K).app (op ⦋0⦌) k)
              have h2 := ConcreteCategory.congr_hom (congr_app hBaseEq (op ⦋0⦌)) k
              exact h1.trans h2)))
          (b k) :=
        hLeg.trans ((hτh.comp_right _).trans (hh k))
      have hEqU : ∀ {u₁ u₂} (hu : u₁ = u₂) {k₁ k₂ : K _⦋0⦌} (hk : k₁ = k₂)
          (h₁ : pB.app (op ⦋0⦌) u₁ = (D.app (op ⦋0⦌) k₁).1)
          (h₂ : pB.app (op ⦋0⦌) u₂ = (D.app (op ⦋0⦌) k₂).1),
          AreHomotopic (undercategoryFunctor B u₂ ≫ eqToHom (congrArg vertexCarrier h₂)) (b k₂) →
          AreHomotopic (undercategoryFunctor B u₁ ≫ eqToHom (congrArg vertexCarrier h₁)) (b k₁) := by
        rintro u₁ _ rfl k₁ _ rfl _ _ h'; exact h'
      exact hEqU hFstk hπk (hCond (σE.app (op ⦋0⦌) k))
        ((ConcreteCategory.congr_hom (congr_app (sectionVertexMap_comp τ) (op ⦋0⦌))
          ((simplicialLeftConeDiagram.app K).app (op ⦋0⦌) k)).trans
          (ConcreteCategory.congr_hom (congr_app hBaseEq (op ⦋0⦌)) k)) hStep
    let σ' : K ⟶ (E' : SSet.{u + 2}) := Subcomplex.lift σE hRange
    have hσ' : σ' ≫ E'.ι = σE := Subcomplex.lift_ι σE hRange
    refine ⟨σ', by rw [← Category.assoc, hσ', hσE_π], ?_⟩
    apply SSet.yonedaEquiv.symm.injective
    apply (sectionSpaceHomEquiv pB (D ≫ rTop.{u}.ι) (Δ[0] : SSet.{u + 2})).injective
    apply Subtype.ext
    dsimp only [sectionToVertex]
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    change CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u + 2}) ≫ (σ' ≫ E'.ι) ≫
      pullback.fst pB (D ≫ rTop.{u}.ι) = _
    rw [hσ', hσE_fst]
    have hRestrEq := sectionVertexMap_sectionSpaceRestriction (simplicialLeftConeDiagram.app K) hBaseEq τ
    rw [← hRestrEq]
    dsimp only [sectionVertexMap]
    rw [← Category.assoc]
    have hLiftFst : CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u + 2}) ≫
        CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
        𝟙 (K ⊗ (Δ[0] : SSet.{u + 2})) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    change (CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u + 2}) ≫
      CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫ _ = _
    rw [hLiftFst, Category.id_comp]
    rfl
  obtain ⟨σf', hσf'_π, hσf'_v⟩ := hFactorE' f τf hf hτf
  obtain ⟨σg', hσg'_π, hσg'_v⟩ := hFactorE' g τg hg hτg
  have hMono : Mono (K ◁ (boundary 1).ι) := by
    have : ∀ d, Mono ((K ◁ (boundary 1).ι).app d) := fun d ↦
      (CategoryTheory.mono_iff_injective _).2 fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦ by
        change (x₁, y₁.1) = (x₂, y₂.1) at h
        obtain ⟨hx, hy⟩ := Prod.mk.inj h
        exact Prod.ext hx (Subtype.ext hy)
    exact NatTrans.mono_of_mono_app _
  have hLiftH : HasLiftingProperty (K ◁ (boundary 1).ι) (E'.ι ≫ π) :=
    (trivialKanFibrations_eq_rlp_monomorphisms ▸ hE'_triv) _ (by rw [monomorphisms.iff]; exact hMono)
  let topH : K ⊗ (∂Δ[1] : SSet.{u + 2}) ⟶ (E' : SSet.{u + 2}) :=
    { app := fun d ↦ ↾fun p ↦
        if stdSimplex.asOrderHom p.2.1 0 = 0 then σf'.app d p.1 else σg'.app d p.1
      naturality := fun d₁ d₂ θ ↦ by
        apply ConcreteCategory.hom_ext
        rintro ⟨x, s, hs⟩
        have hConst : ∀ i j : Fin (d₁.unop.len + 1),
            stdSimplex.asOrderHom s i = stdSimplex.asOrderHom s j := by
          intro i j
          by_contra hne
          apply hs
          intro c
          fin_cases c
          · by_cases hi : stdSimplex.asOrderHom s i = 0
            · exact ⟨i, hi⟩
            · refine ⟨j, ?_⟩
              generalize h1 : stdSimplex.asOrderHom s i = vi
              generalize h2 : stdSimplex.asOrderHom s j = vj
              fin_cases vi <;> fin_cases vj
              · exact (hi h1).elim
              · exact (hi h1).elim
              · rfl
              · exact (hne (h1.trans h2.symm)).elim
          · by_cases hi : stdSimplex.asOrderHom s i = 1
            · exact ⟨i, hi⟩
            · refine ⟨j, ?_⟩
              generalize h1 : stdSimplex.asOrderHom s i = vi
              generalize h2 : stdSimplex.asOrderHom s j = vj
              fin_cases vi <;> fin_cases vj
              · exact (hne (h1.trans h2.symm)).elim
              · rfl
              · exact (hi h1).elim
              · exact (hi h1).elim
        have hEq0 : stdSimplex.asOrderHom ((Δ[1] : SSet.{u + 2}).map θ s) 0 =
            stdSimplex.asOrderHom s 0 :=
          hConst (θ.unop.toOrderHom 0) 0
        change (if stdSimplex.asOrderHom ((Δ[1] : SSet.{u + 2}).map θ s) 0 = 0 then
            σf'.app d₂ (K.map θ x) else σg'.app d₂ (K.map θ x)) =
          (E' : SSet.{u + 2}).map θ
            (if stdSimplex.asOrderHom s 0 = 0 then σf'.app d₁ x else σg'.app d₁ x)
        rw [hEq0]
        split_ifs
        · exact ConcreteCategory.congr_hom (σf'.naturality θ) x
        · exact ConcreteCategory.congr_hom (σg'.naturality θ) x }
  have sqH : CommSq topH (K ◁ (boundary 1).ι) (E'.ι ≫ π)
      (CartesianMonoidalCategory.fst K (Δ[1] : SSet.{u + 2})) := by
    refine ⟨?_⟩
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, s, hs⟩
    change (E'.ι ≫ π).app d (if stdSimplex.asOrderHom s 0 = 0 then σf'.app d x else σg'.app d x) = x
    split_ifs
    · exact ConcreteCategory.congr_hom (congr_app hσf'_π d) x
    · exact ConcreteCategory.congr_hom (congr_app hσg'_π d) x
  let H : K ⊗ (Δ[1] : SSet.{u + 2}) ⟶ (E' : SSet.{u + 2}) := sqH.lift
  have hH_π : H ≫ E'.ι ≫ π = CartesianMonoidalCategory.fst K (Δ[1] : SSet.{u + 2}) := sqH.fac_right
  let hSec : (Δ[1] : SSet.{u + 2}) ⟶ sectionSpace pB (D ≫ rTop.{u}.ι) :=
    (sectionSpaceHomEquiv pB (D ≫ rTop.{u}.ι) (Δ[1] : SSet.{u + 2})).symm
      ⟨H ≫ E'.ι ≫ pullback.fst pB (D ≫ rTop.{u}.ι), by
        rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc E'.ι,
          ← Category.assoc H, hH_π]⟩
  have hSec1 : stdSimplex.δ (1 : Fin 2) ≫ hSec =
      SSet.yonedaEquiv.symm ((sRestr ≫ eBase.hom).app (op ⦋0⦌) τf) := by
    rw [← hσf'_v]
    apply (sectionSpaceHomEquiv pB (D ≫ rTop.{u}.ι) (Δ[0] : SSet.{u + 2})).injective
    apply Subtype.ext
    have hNat : (sectionSpaceHomEquiv pB (D ≫ rTop.{u}.ι) (Δ[0] : SSet.{u + 2})
        (stdSimplex.δ (1 : Fin 2) ≫ hSec)).val =
        (K ◁ stdSimplex.δ (1 : Fin 2)) ≫
          (sectionSpaceHomEquiv pB (D ≫ rTop.{u}.ι) (Δ[1] : SSet.{u + 2}) hSec).val := by
      change uncurry ((stdSimplex.δ (1 : Fin 2) ≫ hSec) ≫ pullback.fst _ _) =
        (K ◁ stdSimplex.δ (1 : Fin 2)) ≫ uncurry (hSec ≫ pullback.fst _ _)
      rw [Category.assoc, uncurry_natural_left]
    rw [hNat]
    dsimp only [hSec, sectionToVertex]
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    have hVal0 : ∀ (d : SimplexCategoryᵒᵖ) (x : (Δ[0] : SSet.{u + 2}).obj d)
        (i : Fin (d.unop.len + 1)),
        stdSimplex.asOrderHom ((stdSimplex.δ (1 : Fin 2)).app d x) i = 0 := by
      intro d x i
      change (1 : Fin 2).succAbove (stdSimplex.asOrderHom x i) = 0
      rw [Fin.eq_zero (stdSimplex.asOrderHom x i)]
      rfl
    let l₁ : (Δ[0] : SSet.{u + 2}) ⟶ (∂Δ[1] : SSet.{u + 2}) :=
      Subcomplex.lift (stdSimplex.δ (1 : Fin 2)) (by
        rintro d _ ⟨x, rfl⟩ hsurj
        obtain ⟨i, hi⟩ := hsurj 1
        exact absurd ((hVal0 d x i).symm.trans hi) (by decide))
    have hδ1 : K ◁ stdSimplex.δ (1 : Fin 2) = (K ◁ l₁) ≫ (K ◁ (boundary 1).ι) :=
      (congrArg (K ◁ ·) (Subcomplex.lift_ι (stdSimplex.δ (1 : Fin 2)) _).symm).trans
        (MonoidalCategory.whiskerLeft_comp K l₁ (boundary 1).ι)
    have hMid : (K ◁ stdSimplex.δ (1 : Fin 2)) ≫ H =
        CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u + 2}) ≫ σf' := by
      rw [hδ1, Category.assoc, sqH.fac_left]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
      have hW : ((K ◁ l₁).app d) (x, y) = (x, l₁.app d y) :=
        Prod.ext
          (congrFun (congrArg (fun g : K ⊗ (Δ[0] : SSet.{u + 2}) ⟶ K ↦
            (g.app d : (K ⊗ (Δ[0] : SSet.{u + 2})).obj d → K.obj d))
            (CartesianMonoidalCategory.whiskerLeft_fst K l₁)) (x, y))
          (congrFun (congrArg (fun g : K ⊗ (Δ[0] : SSet.{u + 2}) ⟶ (∂Δ[1] : SSet.{u + 2}) ↦
            (g.app d : (K ⊗ (Δ[0] : SSet.{u + 2})).obj d → (∂Δ[1] : SSet.{u + 2}).obj d))
            (CartesianMonoidalCategory.whiskerLeft_snd K l₁)) (x, y))
      have hl1 : (l₁.app d y).1 = (stdSimplex.δ (1 : Fin 2)).app d y := rfl
      rw [NatTrans.comp_app, types_comp_apply, hW]
      change (if stdSimplex.asOrderHom (l₁.app d y).1 0 = 0 then σf'.app d x else σg'.app d x) =
        (CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u + 2}) ≫ σf').app d (x, y)
      rw [hl1, hVal0 d y 0]
      simp only [↓reduceIte]
      have hFst : (CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u + 2})).app d (x, y) = x := rfl
      rw [NatTrans.comp_app, types_comp_apply, hFst]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ E'.ι ≫ pullback.fst pB (D ≫ rTop.{u}.ι)) hMid).trans
        (by simp only [Category.assoc]))
  have hSec0 : stdSimplex.δ (0 : Fin 2) ≫ hSec =
      SSet.yonedaEquiv.symm ((sRestr ≫ eBase.hom).app (op ⦋0⦌) τg) := by
    rw [← hσg'_v]
    apply (sectionSpaceHomEquiv pB (D ≫ rTop.{u}.ι) (Δ[0] : SSet.{u + 2})).injective
    apply Subtype.ext
    have hNat : (sectionSpaceHomEquiv pB (D ≫ rTop.{u}.ι) (Δ[0] : SSet.{u + 2})
        (stdSimplex.δ (0 : Fin 2) ≫ hSec)).val =
        (K ◁ stdSimplex.δ (0 : Fin 2)) ≫
          (sectionSpaceHomEquiv pB (D ≫ rTop.{u}.ι) (Δ[1] : SSet.{u + 2}) hSec).val := by
      change uncurry ((stdSimplex.δ (0 : Fin 2) ≫ hSec) ≫ pullback.fst _ _) =
        (K ◁ stdSimplex.δ (0 : Fin 2)) ≫ uncurry (hSec ≫ pullback.fst _ _)
      rw [Category.assoc, uncurry_natural_left]
    rw [hNat]
    dsimp only [hSec, sectionToVertex]
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    have hVal1 : ∀ (d : SimplexCategoryᵒᵖ) (x : (Δ[0] : SSet.{u + 2}).obj d)
        (i : Fin (d.unop.len + 1)),
        stdSimplex.asOrderHom ((stdSimplex.δ (0 : Fin 2)).app d x) i = 1 := by
      intro d x i
      change (0 : Fin 2).succAbove (stdSimplex.asOrderHom x i) = 1
      rw [Fin.eq_zero (stdSimplex.asOrderHom x i)]
      rfl
    let l₀ : (Δ[0] : SSet.{u + 2}) ⟶ (∂Δ[1] : SSet.{u + 2}) :=
      Subcomplex.lift (stdSimplex.δ (0 : Fin 2)) (by
        rintro d _ ⟨x, rfl⟩ hsurj
        obtain ⟨i, hi⟩ := hsurj 0
        exact absurd ((hVal1 d x i).symm.trans hi) (by decide))
    have hδ0 : K ◁ stdSimplex.δ (0 : Fin 2) = (K ◁ l₀) ≫ (K ◁ (boundary 1).ι) :=
      (congrArg (K ◁ ·) (Subcomplex.lift_ι (stdSimplex.δ (0 : Fin 2)) _).symm).trans
        (MonoidalCategory.whiskerLeft_comp K l₀ (boundary 1).ι)
    have hMid : (K ◁ stdSimplex.δ (0 : Fin 2)) ≫ H =
        CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u + 2}) ≫ σg' := by
      rw [hδ0, Category.assoc, sqH.fac_left]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
      have hW : ((K ◁ l₀).app d) (x, y) = (x, l₀.app d y) :=
        Prod.ext
          (congrFun (congrArg (fun g : K ⊗ (Δ[0] : SSet.{u + 2}) ⟶ K ↦
            (g.app d : (K ⊗ (Δ[0] : SSet.{u + 2})).obj d → K.obj d))
            (CartesianMonoidalCategory.whiskerLeft_fst K l₀)) (x, y))
          (congrFun (congrArg (fun g : K ⊗ (Δ[0] : SSet.{u + 2}) ⟶ (∂Δ[1] : SSet.{u + 2}) ↦
            (g.app d : (K ⊗ (Δ[0] : SSet.{u + 2})).obj d → (∂Δ[1] : SSet.{u + 2}).obj d))
            (CartesianMonoidalCategory.whiskerLeft_snd K l₀)) (x, y))
      have hl0 : (l₀.app d y).1 = (stdSimplex.δ (0 : Fin 2)).app d y := rfl
      rw [NatTrans.comp_app, types_comp_apply, hW]
      change (if stdSimplex.asOrderHom (l₀.app d y).1 0 = 0 then σf'.app d x else σg'.app d x) =
        (CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u + 2}) ≫ σg').app d (x, y)
      rw [hl0, hVal1 d y 0]
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
      have hFst : (CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u + 2})).app d (x, y) = x := rfl
      rw [NatTrans.comp_app, types_comp_apply, hFst]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ E'.ι ≫ pullback.fst pB (D ≫ rTop.{u}.ι)) hMid).trans
        (by simp only [Category.assoc]))
  have hπ₀Base : π₀.mk ((sRestr ≫ eBase.hom).app (op ⦋0⦌) τf) =
      π₀.mk ((sRestr ≫ eBase.hom).app (op ⦋0⦌) τg) := by
    refine π₀.sound (Edge.mk (SSet.yonedaEquiv hSec) ?_ ?_)
    · rw [← stdSimplex.yonedaEquiv_δ_comp, hSec1, Equiv.apply_symm_apply]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, hSec0, Equiv.apply_symm_apply]
  have hπ₀Restr : mapπ₀ sRestr (π₀.mk τf) = mapπ₀ sRestr (π₀.mk τg) := by
    have h := congrArg (mapπ₀ eBase.inv) hπ₀Base
    rw [mapπ₀_mk, mapπ₀_mk] at h ⊢
    have hInv : ∀ x, eBase.inv.app (op ⦋0⦌) ((sRestr ≫ eBase.hom).app (op ⦋0⦌) x) =
        sRestr.app (op ⦋0⦌) x := fun x ↦
      ConcreteCategory.congr_hom (congr_app eBase.hom_inv_id (op ⦋0⦌)) (sRestr.app (op ⦋0⦌) x)
    rw [hInv, hInv] at h
    exact h
  have hInj : Function.Injective (mapπ₀ sRestr) := by
    have : (sectionSpace pB qC).KanComplex :=
      LeanFormalizations.Quasicategories.kanComplex_sectionSpace_left
        ((isLeftFibration_iff_leftFibrations pB).1 hpB_lf) qC
    have : (sectionSpace pB (simplicialLeftConeDiagram.app K ≫ qC)).KanComplex :=
      LeanFormalizations.Quasicategories.kanComplex_sectionSpace_left
        ((isLeftFibration_iff_leftFibrations pB).1 hpB_lf) _
    exact (bijective_mapπ₀_of_localized_isIso
      LeanFormalizations.Quasicategories.toKanHomotopyCategory sRestr
      ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2
        hLimSec)).1
  have hπ₀Cone : π₀.mk τf = π₀.mk τg := hInj hπ₀Restr
  have hSameApex := sectionVertexMap_functor_of_same_pi0 B P.cone hπ₀Cone
    (simplicialLeftConeVertex K)
  have hTrans : ∀ {y₁ y₂ : largeCatInfinity.{u} _⦋0⦌} (hy : y₁ = y₂)
      {a₁ a₂ : B.1 ⟶ vertexCarrier y₁},
      AreHomotopic a₁ a₂ →
      AreHomotopic (a₁ ≫ eqToHom (congrArg vertexCarrier hy))
        (a₂ ≫ eqToHom (congrArg vertexCarrier hy)) := by
    rintro y₁ _ rfl a₁ a₂ h; simpa using h
  have hSameApex' := hTrans (congrArg Subtype.val P.apex_eq_app.symm) hSameApex
  have hSimp : ∀ (τ : (sectionSpace pB qC) _⦋0⦌)
      (h1 : pB.app (op ⦋0⦌) ((sectionVertexMap τ).app (op ⦋0⦌) (simplicialLeftConeVertex K)) =
        (P.cone.app (op ⦋0⦌) (simplicialLeftConeVertex K)).1)
      (h2 : pB.app (op ⦋0⦌) ((sectionVertexMap τ).app (op ⦋0⦌) (simplicialLeftConeVertex K)) =
        P.apex.1),
      (undercategoryFunctor B ((sectionVertexMap τ).app (op ⦋0⦌) (simplicialLeftConeVertex K)) ≫
        eqToHom (congrArg vertexCarrier h1)) ≫
        eqToHom (congrArg vertexCarrier (congrArg Subtype.val P.apex_eq_app.symm)) =
        undercategoryFunctor B ((sectionVertexMap τ).app (op ⦋0⦌) (simplicialLeftConeVertex K)) ≫
          eqToHom (congrArg vertexCarrier h2) := by
    intro τ h1 h2; simp
  have huApexF : pB.app (op ⦋0⦌) ((sectionVertexMap τf).app (op ⦋0⦌) (simplicialLeftConeVertex K)) =
      P.apex.1 :=
    (ConcreteCategory.congr_hom (congr_app (sectionVertexMap_comp τf) (op ⦋0⦌))
      (simplicialLeftConeVertex K)).trans (by
        change (P.cone.app (op ⦋0⦌) (simplicialLeftConeVertex K)).1 = P.apex.1
        rw [← P.apex_eq_app])
  have huApexG : pB.app (op ⦋0⦌) ((sectionVertexMap τg).app (op ⦋0⦌) (simplicialLeftConeVertex K)) =
      P.apex.1 :=
    (ConcreteCategory.congr_hom (congr_app (sectionVertexMap_comp τg) (op ⦋0⦌))
      (simplicialLeftConeVertex K)).trans (by
        change (P.cone.app (op ⦋0⦌) (simplicialLeftConeVertex K)).1 = P.apex.1
        rw [← P.apex_eq_app])
  rw [hSimp τf (huApexF.trans (congrArg Subtype.val P.apex_eq_app)) huApexF,
    hSimp τg (huApexG.trans (congrArg Subtype.val P.apex_eq_app)) huApexG] at hSameApex'
  exact hτf.symm.trans (hSameApex'.trans hτg)

/-- The join/maximum map `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` sending `(s, t)` to `max s t`. -/
private def intervalMaxMap :
    (Δ[1] : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) where
  app d := TypeCat.ofHom fun p ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ max (stdSimplex.asOrderHom p.1 i) (stdSimplex.asOrderHom p.2 i),
        fun _ _ h ↦ max_le_max ((stdSimplex.asOrderHom p.1).monotone h)
          ((stdSimplex.asOrderHom p.2).monotone h)⟩)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨s, t⟩
    apply stdSimplex.ext
    intro i
    rfl

private theorem whiskerLeft_app {A B C : SSet.{u + 1}} (f : B ⟶ C) (d : SimplexCategoryᵒᵖ)
    (a : A.obj d) (b : B.obj d) : ((A ◁ f).app d) (a, b) = (a, f.app d b) := by
  refine Prod.ext ?_ ?_
  · exact congrFun (congrArg (fun g : A ⊗ B ⟶ A ↦ (g.app d : (A ⊗ B).obj d → A.obj d))
      (CartesianMonoidalCategory.whiskerLeft_fst A f)) (a, b)
  · exact congrFun (congrArg (fun g : A ⊗ B ⟶ C ↦ (g.app d : (A ⊗ B).obj d → C.obj d))
      (CartesianMonoidalCategory.whiskerLeft_snd A f)) (a, b)

private theorem lift_app {A B C : SSet.{u + 1}} (f : A ⟶ B) (g : A ⟶ C) (d : SimplexCategoryᵒᵖ)
    (a : A.obj d) : (CartesianMonoidalCategory.lift f g).app d a = (f.app d a, g.app d a) := by
  refine Prod.ext ?_ ?_
  · exact congrFun (congrArg (fun k : A ⟶ B ↦ (k.app d : A.obj d → B.obj d))
      (CartesianMonoidalCategory.lift_fst f g)) a
  · exact congrFun (congrArg (fun k : A ⟶ C ↦ (k.app d : A.obj d → C.obj d))
      (CartesianMonoidalCategory.lift_snd f g)) a

private theorem isLeftExact_edgePushforward {x y : (rTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (β : Edge x y) : IsLeftExact (ToposShape.edgePushforward β) := by
  let : (vertexCarrier x.1).Quasicategory := (isInfinityTopos_of_mem_rTop x).quasicategory
  let : (vertexCarrier y.1).Quasicategory := (isInfinityTopos_of_mem_rTop y).quasicategory
  obtain ⟨p, hp⟩ := ToposShape.exists_geometricMorphism_pushforward_eq β
  rw [← hp]
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams
    (isInfinityTopos_of_mem_rTop x).admitsFiniteColimits_op p.pushforward).2 fun K _ q hq ↦
    p.adjunction.isLimitDiagram_comp q hq

set_option maxHeartbeats 400000 in
/-- **Equivalence detection for morphisms with stagewise-subterminal target.**
An edge `e : u ⟶ v` in the apex of a preserved `RTop` limit cone whose target becomes
`(-1)`-truncated in every stage is an equivalence whenever every stage leg sends `e` to an
equivalence. -/
private theorem isIso_homMk_of_legs_isIso_subterminal {K : SSet.{u + 2}}
    {D : K ⟶ (rTop.{u} : SSet.{u + 2})} (P : CofilteredRTopLimitCone D)
    {u v : (vertexCarrier P.apex.1) _⦋0⦌} (e : Edge u v)
    (hv : ∀ k : K _⦋0⦌,
      let : (vertexCarrier (D.app (op ⦋0⦌) k).1).Quasicategory :=
        (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k)).quasicategory
      IsTruncatedObject (-1) ((ToposShape.edgePushforward (P.leg k)).app (op ⦋0⦌) v))
    (he : ∀ k : K _⦋0⦌,
      let : (vertexCarrier (D.app (op ⦋0⦌) k).1).Quasicategory :=
        (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k)).quasicategory
      IsIso (HomotopyCategory.homMk (e.map (ToposShape.edgePushforward (P.leg k))))) :
    let : (vertexCarrier P.apex.1).Quasicategory :=
      (isInfinityTopos_of_mem_rTop P.apex).quasicategory
    IsIso (HomotopyCategory.homMk e) := by
  let : (vertexCarrier P.apex.1).Quasicategory := (isInfinityTopos_of_mem_rTop P.apex).quasicategory
  let B : SmallQuasicategory.{u + 1} := ⟨(Δ[1] : SSet.{u + 1}), inferInstance⟩
  let f : B.1 ⟶ vertexCarrier P.apex.1 := SSet.yonedaEquiv.symm e.edge
  let g : B.1 ⟶ vertexCarrier P.apex.1 := SSet.const v
  let b : ∀ k : K _⦋0⦌, B.1 ⟶ vertexCarrier (D.app (op ⦋0⦌) k).1 :=
    fun k ↦ g ≫ ToposShape.edgePushforward (P.leg k)
  have hConstApp0 : ∀ {C : SSet.{u + 1}} (x : C _⦋0⦌) {Z : SSet.{u + 1}} (z : Z _⦋0⦌),
      (SSet.const x : Z ⟶ C).app (op ⦋0⦌) z = x := by
    intro C x Z z
    rw [SSet.const_app]
    have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext i; fin_cases i; rfl
    change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
    rw [h0, op_id, CategoryTheory.Functor.map_id]; rfl
  have hb_sub : ∀ k : K _⦋0⦌,
      let : (vertexCarrier (D.app (op ⦋0⦌) k).1).Quasicategory :=
        (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k)).quasicategory
      IsTruncatedObject (-1) (functionSpaceVertexEquiv B.1 _ (b k)) := by
    intro k
    let : (vertexCarrier (D.app (op ⦋0⦌) k).1).Quasicategory :=
      (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k)).quasicategory
    refine isTruncatedObject_functionSpaceVertexEquiv (b k) fun a ↦ ?_
    have hEq : (b k).app (op ⦋0⦌) a = (ToposShape.edgePushforward (P.leg k)).app (op ⦋0⦌) v := by
      dsimp only [b, g]
      rw [SSet.const_comp]
      exact hConstApp0 _ _
    rw [hEq]
    exact hv k
  have hb_compat : ∀ {k₀ k₁ : K _⦋0⦌} (α : Edge k₀ k₁),
      AreHomotopic (b k₀ ≫ ToposShape.edgePushforward (α.map D)) (b k₁) := by
    intro k₀ k₁ α
    dsimp only [b]
    rw [Category.assoc]
    exact (areHomotopic_leg_comp_edgePushforward P α).symm.comp_left g
  have hf_k : ∀ k : K _⦋0⦌, AreHomotopic (f ≫ ToposShape.edgePushforward (P.leg k)) (b k) := by
    intro k
    let C := vertexCarrier (D.app (op ⦋0⦌) k).1
    let : C.Quasicategory := (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k)).quasicategory
    let pk := ToposShape.edgePushforward (P.leg k)
    let H : (Δ[1] : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ C := intervalMaxMap ≫ f ≫ pk
    have hMax0 : ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 2)) ≫ intervalMaxMap =
        CartesianMonoidalCategory.fst (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨s, y⟩
      change intervalMaxMap.app d ((((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 2)).app d) (s, y)) = s
      rw [whiskerLeft_app]
      apply stdSimplex.ext; intro i
      change max (stdSimplex.asOrderHom s i)
          ((1 : Fin 2).succAbove (stdSimplex.asOrderHom y i)) = stdSimplex.asOrderHom s i
      rw [Fin.eq_zero (stdSimplex.asOrderHom y i)]
      exact max_eq_left (Fin.zero_le _)
    have hMax1 : ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (0 : Fin 2)) ≫ intervalMaxMap =
        SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨s, y⟩
      change intervalMaxMap.app d ((((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (0 : Fin 2)).app d) (s, y)) =
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
          (Δ[1] : SSet.{u + 1}) ⊗ (Δ[0] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1})).app d (s, y)
      rw [whiskerLeft_app]
      apply stdSimplex.ext; intro i
      change max (stdSimplex.asOrderHom s i)
          ((0 : Fin 2).succAbove (stdSimplex.asOrderHom y i)) = (1 : Fin 2)
      rw [Fin.eq_zero (stdSimplex.asOrderHom y i)]
      exact max_eq_right (Fin.le_last _)
    have hv1 : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = v := by
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const v := by
        dsimp only [f]; rw [e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
      have hApp := ConcreteCategory.congr_hom (congr_app h0 (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 0)
      have hδ0 : (stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          stdSimplex.obj₀Equiv.symm 1 := by
        apply stdSimplex.ext; intro i; fin_cases i; rfl
      rw [NatTrans.comp_app, types_comp_apply, hδ0] at hApp
      exact hApp.trans (hConstApp0 v _)
    let eH : Edge (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) C (f ≫ pk))
        (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) C (b k)) :=
      Edge.mk (SSet.yonedaEquiv (curry H))
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp]
          apply SSet.yonedaEquiv.symm.injective
          rw [Equiv.symm_apply_apply]
          apply uncurry_injective
          rw [uncurry_natural_left, uncurry_curry, uncurry_functionSpaceVertex]
          dsimp only [H]
          rw [← Category.assoc, hMax0])
        (by
          rw [← stdSimplex.yonedaEquiv_δ_comp]
          apply SSet.yonedaEquiv.symm.injective
          rw [Equiv.symm_apply_apply]
          apply uncurry_injective
          rw [uncurry_natural_left, uncurry_curry, uncurry_functionSpaceVertex]
          dsimp only [H, b, g]
          rw [← Category.assoc, hMax1, SSet.const_comp, SSet.const_comp, SSet.comp_const]
          exact congrArg SSet.const (congrArg (pk.app (op ⦋0⦌)) hv1))
    have hIsoH : IsIso (HomotopyCategory.homMk eH) := by
      rw [LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff]
      intro a
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
      have hEvalEdge : ∀ j : Fin 2,
          (eH.map (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
            (Δ[1] : SSet.{u + 1}) C (stdSimplex.obj₀Equiv.symm j))).edge =
          SSet.yonedaEquiv (CartesianMonoidalCategory.lift
            (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H) := by
        intro j
        rw [Edge.map_edge]
        change (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
            (Δ[1] : SSet.{u + 1}) C (stdSimplex.obj₀Equiv.symm j)).app (op ⦋1⦌)
          (SSet.yonedaEquiv (curry H)) = _
        rw [← SSet.yonedaEquiv_comp]
        have hComp : curry H ≫ LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
            (Δ[1] : SSet.{u + 1}) C (stdSimplex.obj₀Equiv.symm j) =
            CartesianMonoidalCategory.lift
              (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H := by
          dsimp only [LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation]
          have hLift : curry H ≫ CartesianMonoidalCategory.lift
              (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 ((ihom (Δ[1] : SSet.{u + 1})).obj C)) =
              CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm j))
                (𝟙 (Δ[1] : SSet.{u + 1})) ≫ ((Δ[1] : SSet.{u + 1}) ◁ curry H) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          rw [← Category.assoc, hLift, Category.assoc, ← uncurry_eq, uncurry_curry]
        rw [hComp]
      fin_cases i
      · have h0 : CartesianMonoidalCategory.lift
            (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
            intervalMaxMap = 𝟙 (Δ[1] : SSet.{u + 1}) := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
          change intervalMaxMap.app d ((CartesianMonoidalCategory.lift
              (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
              (𝟙 (Δ[1] : SSet.{u + 1}))).app d s) = s
          rw [lift_app]
          apply stdSimplex.ext; intro t
          change max (0 : Fin 2) (stdSimplex.asOrderHom s t) = stdSimplex.asOrderHom s t
          exact max_eq_right (Fin.zero_le _)
        have hEq : (eH.map (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
            (Δ[1] : SSet.{u + 1}) C (stdSimplex.obj₀Equiv.symm 0))).edge = (e.map pk).edge := by
          rw [hEvalEdge 0]
          dsimp only [H]
          rw [← Category.assoc, h0, Category.id_comp, SSet.yonedaEquiv_comp]
          dsimp only [f]
          rw [Equiv.apply_symm_apply]
          rfl
        exact isIso_homMk_of_edge_val_eq hEq (he k)
      · have h1 : CartesianMonoidalCategory.lift
            (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
            intervalMaxMap = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
          change intervalMaxMap.app d ((CartesianMonoidalCategory.lift
              (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
              (𝟙 (Δ[1] : SSet.{u + 1}))).app d s) =
            (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
              (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1})).app d s
          rw [lift_app]
          apply stdSimplex.ext; intro t
          change max (1 : Fin 2) (stdSimplex.asOrderHom s t) = (1 : Fin 2)
          exact max_eq_left (Fin.le_last _)
        have hEq : (eH.map (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
            (Δ[1] : SSet.{u + 1}) C (stdSimplex.obj₀Equiv.symm 1))).edge =
            (Edge.id (pk.app (op ⦋0⦌) v)).edge := by
          rw [hEvalEdge 1]
          dsimp only [H]
          rw [← Category.assoc, h1, SSet.const_comp]
          have hfpk : (f ≫ pk).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
              pk.app (op ⦋0⦌) v := congrArg (pk.app (op ⦋0⦌)) hv1
          rw [hfpk]
          change (SSet.const (pk.app (op ⦋0⦌) v) : (Δ[1] : SSet.{u + 1}) ⟶ C).app (op ⦋1⦌)
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = C.σ 0 (pk.app (op ⦋0⦌) v)
          rw [SSet.const_app]
          have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
            ext i; fin_cases i <;> rfl
          change C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _ = C.map (SimplexCategory.σ (0 : Fin 1)).op _
          rw [hσ]
        exact isIso_homMk_of_edge_val_eq hEq (by rw [HomotopyCategory.homMk_id]; infer_instance)
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact ⟨asIso (HomotopyCategory.homMk eH)⟩
  have hfg : AreHomotopic f g :=
    areHomotopic_of_legs_of_preservedLimitCone P B b hb_sub hb_compat hf_k
      (fun _ ↦ AreHomotopic.refl _)
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hfg
  obtain ⟨iso⟩ := hfg
  let : (functorSimplicialSet B.1 (vertexCarrier P.apex.1)).Quasicategory :=
    (inferInstance : ((ihom B.1).obj (vertexCarrier P.apex.1)).Quasicategory)
  obtain ⟨h, hh⟩ := exists_edge_of_homotopyCategory_hom iso.hom
  have hhIso : IsIso (HomotopyCategory.homMk h) := hh ▸ inferInstance
  have hPointIso : ∀ a : (Δ[1] : SSet.{u + 1}) _⦋0⦌,
      IsIso (HomotopyCategory.homMk (functionSpaceEdgeValue h a)) := by
    intro a
    have hEvalIso := (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff h).1
      hhIso a
    exact isIso_homMk_of_edge_val_eq
      (e₂ := h.map (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation _ _ a))
      (functionSpaceEdgeValue_edge h a) hEvalIso
  let idEdge : Edge (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u + 1}) _⦋0⦌)
      (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
    Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id]
        apply stdSimplex.ext; intro i; fin_cases i; rfl)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id]
        apply stdSimplex.ext; intro i; fin_cases i; rfl)
  have hNat := functionSpaceEdgeValue_naturality h idEdge
  have hIso0 : IsIso (HomotopyCategory.homMk
      (functionSpaceEdgeValue h (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) := hPointIso _
  have hIso1 : IsIso (HomotopyCategory.homMk
      (functionSpaceEdgeValue h (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) := hPointIso _
  have hIsoG : IsIso (HomotopyCategory.homMk (idEdge.map g)) := by
    have hEqG : (idEdge.map g).edge = (Edge.id v).edge := by
      dsimp only [g, idEdge]
      rw [Edge.map_edge, SSet.const_app]
      have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
        ext i; fin_cases i <;> rfl
      change (vertexCarrier P.apex.1).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _ =
        (vertexCarrier P.apex.1).map (SimplexCategory.σ (0 : Fin 1)).op _
      rw [hσ]
    exact isIso_homMk_of_edge_val_eq hEqG (by rw [HomotopyCategory.homMk_id]; infer_instance)
  have hIsoComp : IsIso (HomotopyCategory.homMk (idEdge.map f) ≫
      HomotopyCategory.homMk (functionSpaceEdgeValue h (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) := by
    rw [hNat]
    infer_instance
  have hIsoF : IsIso (HomotopyCategory.homMk (idEdge.map f)) :=
    IsIso.of_isIso_comp_right (HomotopyCategory.homMk (idEdge.map f))
      (HomotopyCategory.homMk (functionSpaceEdgeValue h (stdSimplex.obj₀Equiv.symm (1 : Fin 2))))
  have hEqF : e.edge = (idEdge.map f).edge := by
    rw [Edge.map_edge]
    change e.edge = f.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    exact (Equiv.apply_symm_apply _ _).symm
  exact isIso_homMk_of_edge_val_eq hEqF hIsoF

/-- **Subterminality detection for preserved `RTop` limit cones.**
An object of the apex whose image under every stage leg is `(-1)`-truncated is itself
`(-1)`-truncated. -/
private theorem isTruncatedObject_neg_one_of_legs {K : SSet.{u + 2}}
    {D : K ⟶ (rTop.{u} : SSet.{u + 2})} (P : CofilteredRTopLimitCone D)
    (x : (vertexCarrier P.apex.1) _⦋0⦌)
    (hx : ∀ k : K _⦋0⦌,
      let : (vertexCarrier (D.app (op ⦋0⦌) k).1).Quasicategory :=
        (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k)).quasicategory
      IsTruncatedObject (-1) ((ToposShape.edgePushforward (P.leg k)).app (op ⦋0⦌) x)) :
    let : (vertexCarrier P.apex.1).Quasicategory :=
      (isInfinityTopos_of_mem_rTop P.apex).quasicategory
    IsTruncatedObject (-1) x := by
  let X := vertexCarrier P.apex.1
  have hXTopos := isInfinityTopos_of_mem_rTop P.apex
  let : X.Quasicategory := hXTopos.quasicategory
  have hFinLim : ∀ ⦃J : SSet.{u + 1}⦄, J.Finite → ∀ p : J ⟶ X, ∃ c, IsInfinityLimit p c :=
    fun _ _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      hXTopos.admitsFiniteColimits_op _ p
  let p0 := (Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u + 1}))).to X
  obtain ⟨v0, hv0⟩ := hFinLim (by infer_instance) p0
  have := isIso_simplicialOvercategoryProjection_of_isInitial Subcomplex.isInitialBot p0
  let t : X _⦋0⦌ := (simplicialOvercategoryProjection p0).app (op ⦋0⦌) v0
  have ht : IsTruncatedObject (-2) t := (isTruncatedObject_neg_two_iff_isFinal _).2
    (hv0.map_iso (asIso (simplicialOvercategoryProjection p0)))
  obtain ⟨T⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1 ht).isTerminal_homotopyCategory
  obtain ⟨f, -⟩ := exists_edge_of_homotopyCategory_hom (T.from (HomotopyCategory.mk x))
  obtain ⟨A, hA⟩ := exists_isMonoPullbackSquare
    (isCartesianFibration_arrowTarget_iff_cospanLimits.2 (hFinLim (by infer_instance))) f f
  have hIsoPB : IsIso (HomotopyCategory.homMk (pullbackEdge hA)) := by
    apply isIso_homMk_of_legs_isIso_subterminal P (pullbackEdge hA) hx
    intro k
    let : (vertexCarrier (D.app (op ⦋0⦌) k).1).Quasicategory :=
      (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k)).quasicategory
    have hpk := isLeftExact_edgePushforward (P.leg k)
    have hIsoK := isIso_pullbackEdge_of_edge (mapPullbackSquare hA hpk)
      (hpk.isTruncatedObject_map hFinLim (-2) ht) (hx k)
      (Edge.id ((ToposShape.edgePushforward (P.leg k)).app (op ⦋0⦌) x))
    exact isIso_homMk_of_edge_val_eq (pullbackEdge_map_edge hA hpk) hIsoK
  have hEqv : IsEquivalenceEdge (arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ A))) := by
    unfold IsEquivalenceEdge
    exact isIso_homMk_of_edge_val_eq (pullbackEdge_edge hA).symm hIsoPB
  have hfMono : IsMonomorphism f :=
    isMonomorphism_of_isCartesianEdge f hA.1 hA.2.1 hA.2.2 hEqv
  exact (isTruncatedObject_source_iff_isTruncatedMorphism
    (ht.mono (by decide : (-2 : ℤ) ≤ -1)) f).2 hfMono

set_option maxHeartbeats 400000 in
/-- **Pair-lifting lemma for preserved `RTop` limit cones.**
A family of stagewise subterminal objects `(b k)` that admits simultaneous lifts on every pair
`(k₀, k₁)` lifts simultaneously to a subterminal object of the limit apex. -/
private theorem exists_subterminal_lift_of_pair_lifts {K : SSet.{u + 2}}
    {D : K ⟶ (rTop.{u} : SSet.{u + 2})} (P : CofilteredRTopLimitCone D)
    (b : ∀ k : K _⦋0⦌, (vertexCarrier (D.app (op ⦋0⦌) k).1) _⦋0⦌)
    (hb_sub : ∀ k : K _⦋0⦌,
      let : (vertexCarrier (D.app (op ⦋0⦌) k).1).Quasicategory :=
        (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k)).quasicategory
      IsTruncatedObject (-1) (b k))
    (hpair : ∀ k₀ k₁ : K _⦋0⦌,
      ∃ w : (vertexCarrier P.apex.1) _⦋0⦌,
        Nonempty (HomotopyCategory.mk ((ToposShape.edgePushforward (P.leg k₀)).app (op ⦋0⦌) w) ≅
          HomotopyCategory.mk (b k₀)) ∧
        Nonempty (HomotopyCategory.mk ((ToposShape.edgePushforward (P.leg k₁)).app (op ⦋0⦌) w) ≅
          HomotopyCategory.mk (b k₁))) :
    let : (vertexCarrier P.apex.1).Quasicategory :=
      (isInfinityTopos_of_mem_rTop P.apex).quasicategory
    ∃ x : (vertexCarrier P.apex.1) _⦋0⦌,
      IsTruncatedObject (-1) x ∧
      ∀ k : K _⦋0⦌,
        Nonempty (HomotopyCategory.mk ((ToposShape.edgePushforward (P.leg k)).app (op ⦋0⦌) x) ≅
          HomotopyCategory.mk (b k)) := by
  let : (vertexCarrier P.apex.1).Quasicategory := (isInfinityTopos_of_mem_rTop P.apex).quasicategory
  let B : SmallQuasicategory.{u + 1} := ⟨(Δ[0] : SSet.{u + 1}), inferInstance⟩
  let b' : ∀ k : K _⦋0⦌, B.1 ⟶ vertexCarrier (D.app (op ⦋0⦌) k).1 := fun k ↦ SSet.const (b k)
  have hConstIso : ∀ {C : SSet.{u + 1}} [C.Quasicategory] {x y : C _⦋0⦌},
      Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) ↔
        AreHomotopic (SSet.const x : B.1 ⟶ C) (SSet.const y : B.1 ⟶ C) := by
    intro C _ x y
    constructor
    · rintro ⟨e⟩
      obtain ⟨exy, hxy⟩ := exists_edge_of_homotopyCategory_hom e.hom
      have hIso : IsIso (HomotopyCategory.homMk exy) := hxy ▸ inferInstance
      let H : (Δ[0] : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ C :=
        CartesianMonoidalCategory.snd (Δ[0] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫
          SSet.yonedaEquiv.symm exy.edge
      let eH : Edge (functionSpaceVertexEquiv (Δ[0] : SSet.{u + 1}) C (SSet.const x))
          (functionSpaceVertexEquiv (Δ[0] : SSet.{u + 1}) C (SSet.const y)) :=
        Edge.mk (SSet.yonedaEquiv (curry H))
          (by
            rw [← stdSimplex.yonedaEquiv_δ_comp]
            apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
            apply uncurry_injective
            rw [uncurry_natural_left, uncurry_curry, uncurry_functionSpaceVertex]
            dsimp only [H]
            rw [← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc,
              exy.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const,
              SSet.comp_const]
            rfl)
          (by
            rw [← stdSimplex.yonedaEquiv_δ_comp]
            apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
            apply uncurry_injective
            rw [uncurry_natural_left, uncurry_curry, uncurry_functionSpaceVertex]
            dsimp only [H]
            rw [← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc,
              exy.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const,
              SSet.comp_const]
            rfl)
      have hIsoH : IsIso (HomotopyCategory.homMk eH) := by
        rw [LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff]
        intro a
        have hEq : (eH.map (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
            (Δ[0] : SSet.{u + 1}) C a)).edge = exy.edge := by
          rw [Edge.map_edge]
          change (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
              (Δ[0] : SSet.{u + 1}) C a).app (op ⦋1⦌) (SSet.yonedaEquiv (curry H)) = exy.edge
          rw [← SSet.yonedaEquiv_comp]
          have hComp : curry H ≫ LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
              (Δ[0] : SSet.{u + 1}) C a = SSet.yonedaEquiv.symm exy.edge := by
            dsimp only [LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation]
            have hLift : curry H ≫ CartesianMonoidalCategory.lift (SSet.const a)
                (𝟙 ((ihom (Δ[0] : SSet.{u + 1})).obj C)) =
                CartesianMonoidalCategory.lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
                  ((Δ[0] : SSet.{u + 1}) ◁ curry H) := by
              apply CartesianMonoidalCategory.hom_ext <;> simp
            rw [← Category.assoc, hLift, Category.assoc, ← uncurry_eq, uncurry_curry]
            dsimp only [H]
            rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
          rw [hComp, Equiv.apply_symm_apply]
        exact isIso_homMk_of_edge_val_eq hEq hIso
      rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      exact ⟨asIso (HomotopyCategory.homMk eH)⟩
    · intro h
      obtain ⟨e⟩ := h.nonempty_mapHomotopyCategory_iso
      have hxEq : (SSet.const x : B.1 ⟶ C).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
        rw [SSet.const_app]
        have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext i; fin_cases i; rfl
        change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
        rw [h0, op_id, CategoryTheory.Functor.map_id]; rfl
      have hyEq : (SSet.const y : B.1 ⟶ C).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = y := by
        rw [SSet.const_app]
        have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext i; fin_cases i; rfl
        change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
        rw [h0, op_id, CategoryTheory.Functor.map_id]; rfl
      exact ⟨eqToIso (congrArg HomotopyCategory.mk hxEq.symm) ≪≫
        e.app (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 0)) ≪≫
        eqToIso (congrArg HomotopyCategory.mk hyEq)⟩
  have hb_sub' : ∀ k : K _⦋0⦌,
      let : (vertexCarrier (D.app (op ⦋0⦌) k).1).Quasicategory :=
        (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k)).quasicategory
      IsTruncatedObject (-1) (functionSpaceVertexEquiv B.1 _ (b' k)) := by
    intro k
    let : (vertexCarrier (D.app (op ⦋0⦌) k).1).Quasicategory :=
      (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k)).quasicategory
    refine isTruncatedObject_functionSpaceVertexEquiv (b' k) fun a ↦ ?_
    have hEq : (b' k).app (op ⦋0⦌) a = b k := by
      dsimp only [b']
      rw [SSet.const_app]
      have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext i; fin_cases i; rfl
      change (vertexCarrier (D.app (op ⦋0⦌) k).1).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (b k) =
        b k
      rw [h0, op_id, CategoryTheory.Functor.map_id]; rfl
    rw [hEq]
    exact hb_sub k
  have hb_compat : ∀ {k₀ k₁ : K _⦋0⦌} (α : Edge k₀ k₁),
      AreHomotopic (b' k₀ ≫ ToposShape.edgePushforward (α.map D)) (b' k₁) := by
    intro k₀ k₁ α
    let : (vertexCarrier (D.app (op ⦋0⦌) k₀).1).Quasicategory :=
      (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k₀)).quasicategory
    let : (vertexCarrier (D.app (op ⦋0⦌) k₁).1).Quasicategory :=
      (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k₁)).quasicategory
    obtain ⟨w, hw0, hw1⟩ := hpair k₀ k₁
    have h0 : AreHomotopic (SSet.const w ≫ ToposShape.edgePushforward (P.leg k₀)) (b' k₀) := by
      rw [SSet.const_comp]
      exact hConstIso.1 hw0
    have h1 : AreHomotopic (SSet.const w ≫ ToposShape.edgePushforward (P.leg k₁)) (b' k₁) := by
      rw [SSet.const_comp]
      exact hConstIso.1 hw1
    have hTri : AreHomotopic
        ((SSet.const w : B.1 ⟶ vertexCarrier P.apex.1) ≫ ToposShape.edgePushforward (P.leg k₀) ≫
          ToposShape.edgePushforward (α.map D))
        ((SSet.const w : B.1 ⟶ vertexCarrier P.apex.1) ≫ ToposShape.edgePushforward (P.leg k₁)) :=
      (areHomotopic_leg_comp_edgePushforward P α).symm.comp_left _
    exact (h0.symm.comp_right _).trans (by rw [Category.assoc]; exact hTri.trans h1)
  obtain ⟨f, hf⟩ := exists_lift_of_preservedLimitCone P B b' hb_sub' hb_compat
  let x : (vertexCarrier P.apex.1) _⦋0⦌ := SSet.yonedaEquiv f
  have hfConst : f = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  have hxIso : ∀ k : K _⦋0⦌,
      Nonempty (HomotopyCategory.mk ((ToposShape.edgePushforward (P.leg k)).app (op ⦋0⦌) x) ≅
        HomotopyCategory.mk (b k)) := by
    intro k
    let : (vertexCarrier (D.app (op ⦋0⦌) k).1).Quasicategory :=
      (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k)).quasicategory
    have hfk := hf k
    rw [hfConst, SSet.const_comp] at hfk
    exact hConstIso.2 hfk
  refine ⟨x, isTruncatedObject_neg_one_of_legs P x fun k ↦ ?_, hxIso⟩
  let : (vertexCarrier (D.app (op ⦋0⦌) k).1).Quasicategory :=
    (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k)).quasicategory
  obtain ⟨iso⟩ := hxIso k
  exact (isTruncatedObject_iff_of_iso iso (-1)).2 (hb_sub k)

/-- **Order separation on subterminal objects for preserved `RTop` limit cones.**
Between two subterminal objects of the apex, a morphism exists whenever a morphism exists after
applying every stage leg. -/
private theorem subterminalClass_le_of_legs_le {K : SSet.{u + 2}}
    {D : K ⟶ (rTop.{u} : SSet.{u + 2})} (P : CofilteredRTopLimitCone D)
    {a b : (vertexCarrier P.apex.1) _⦋0⦌}
    (ha : let : (vertexCarrier P.apex.1).Quasicategory :=
        (isInfinityTopos_of_mem_rTop P.apex).quasicategory
      IsTruncatedObject (-1) a)
    (hb : let : (vertexCarrier P.apex.1).Quasicategory :=
        (isInfinityTopos_of_mem_rTop P.apex).quasicategory
      IsTruncatedObject (-1) b)
    (h : ∀ k : K _⦋0⦌,
      Nonempty (Edge ((ToposShape.edgePushforward (P.leg k)).app (op ⦋0⦌) a)
        ((ToposShape.edgePushforward (P.leg k)).app (op ⦋0⦌) b))) :
    Nonempty (Edge a b) := by
  let X := vertexCarrier P.apex.1
  have hXTopos := isInfinityTopos_of_mem_rTop P.apex
  let : X.Quasicategory := hXTopos.quasicategory
  have hFinLim : ∀ ⦃J : SSet.{u + 1}⦄, J.Finite → ∀ p : J ⟶ X, ∃ c, IsInfinityLimit p c :=
    fun _ _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      hXTopos.admitsFiniteColimits_op _ p
  let p0 := (Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u + 1}))).to X
  obtain ⟨v0, hv0⟩ := hFinLim (by infer_instance) p0
  have := isIso_simplicialOvercategoryProjection_of_isInitial Subcomplex.isInitialBot p0
  let t : X _⦋0⦌ := (simplicialOvercategoryProjection p0).app (op ⦋0⦌) v0
  have ht : IsTruncatedObject (-2) t := (isTruncatedObject_neg_two_iff_isFinal _).2
    (hv0.map_iso (asIso (simplicialOvercategoryProjection p0)))
  obtain ⟨T⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1 ht).isTerminal_homotopyCategory
  obtain ⟨f, -⟩ := exists_edge_of_homotopyCategory_hom (T.from (HomotopyCategory.mk a))
  obtain ⟨m, -⟩ := exists_edge_of_homotopyCategory_hom (T.from (HomotopyCategory.mk b))
  obtain ⟨A, hA⟩ := exists_isMonoPullbackSquare
    (isCartesianFibration_arrowTarget_iff_cospanLimits.2 (hFinLim (by infer_instance))) f m
  have hIsoPB : IsIso (HomotopyCategory.homMk (pullbackEdge hA)) := by
    apply isIso_homMk_of_legs_isIso_subterminal P (pullbackEdge hA)
    · intro k
      let : (vertexCarrier (D.app (op ⦋0⦌) k).1).Quasicategory :=
        (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k)).quasicategory
      exact (isLeftExact_edgePushforward (P.leg k)).isTruncatedObject_map hFinLim (-1) ha
    · intro k
      let : (vertexCarrier (D.app (op ⦋0⦌) k).1).Quasicategory :=
        (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k)).quasicategory
      have hpk := isLeftExact_edgePushforward (P.leg k)
      obtain ⟨ek⟩ := h k
      have hIsoK := isIso_pullbackEdge_of_edge (mapPullbackSquare hA hpk)
        (hpk.isTruncatedObject_map hFinLim (-2) ht)
        (hpk.isTruncatedObject_map hFinLim (-1) hb) ek
      exact isIso_homMk_of_edge_val_eq (pullbackEdge_map_edge hA hpk) hIsoK
  obtain ⟨k, -⟩ := exists_pullback_square hA
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom (inv (HomotopyCategory.homMk (pullbackEdge hA)) ≫ k)
  exact ⟨e⟩

end PairLifting

/-! ### Section 3: Subterminals of `𝒮_{/K}`, closed-embedding extraction, and HTT Remark 7.1.6.13 -/

section SpacesSliceSubterminals

private theorem joinStdIso_one_zero_δ_castSucc (i : Fin 2) :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 1 0).hom =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).hom ≫
        stdSimplex.δ i.castSucc := by
  have hi : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
      SimplexCategory.δ i.castSucc := by
    fin_cases i <;> decide
  have hn := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u + 1}
    (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id, hi] at hn
  exact hn

private theorem joinStdIso_one_zero_inl :
    LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[1] : SSet.{u + 1}) Δ[0] ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 1 0).hom =
      stdSimplex.δ (2 : Fin 3) := by
  rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  exact congrArg stdSimplex.map
    (by decide : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (2 : Fin 3))

private theorem joinStdIso_one_zero_inr :
    LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[1] : SSet.{u + 1}) Δ[0] ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 1 0).hom =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
  rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr,
    CosimplicialObject.δ, CosimplicialObject.δ, ← stdSimplex.map_comp]
  exact congrArg stdSimplex.map
    (by decide : AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ =
      SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3))

private theorem sharedOvercategoryVertex_simplexEquiv_val_aux {C : SSet.{u + 1}}
    {c d : C _⦋0⦌} (f : Edge c d) :
    ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
      (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ C) ⦋0⦌) (sharedOvercategoryVertex f)).val =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).hom ≫
        SSet.yonedaEquiv.symm f.edge :=
  congrArg Subtype.val
    ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
      (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ C) ⦋0⦌).apply_symm_apply _)

/-- Every 2-simplex `σ : h.CompStruct g f` in `C` lifts to an edge in `C_{/d}` from
`overcategoryVertex f` to `overcategoryVertex g` whose image under the slice projection is `h`. -/
private theorem exists_overcategoryEdge_of_compStruct {C : SSet.{u + 1}}
    {a b d : C _⦋0⦌} {f : Edge a d} {g : Edge b d} {h : Edge a b}
    (σ : h.CompStruct g f) :
    ∃ e : Edge (overcategoryVertex f) (overcategoryVertex g),
      (e.map (simplicialOvercategoryProjection
        (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ C))).edge = h.edge := by
  let p : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const d
  let Φ : LeanFormalizations.Quasicategories.simplicialJoin (Δ[1] : SSet.{u + 1}) Δ[0] ⟶ C :=
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 1 0).hom ≫
      SSet.yonedaEquiv.symm σ.simplex
  have hΦ_inr : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[1] : SSet.{u + 1}) Δ[0] ≫
      Φ = p := by
    dsimp only [Φ, p]
    rw [← Category.assoc, joinStdIso_one_zero_inr, Category.assoc]
    have hd0 : stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm σ.simplex =
        SSet.yonedaEquiv.symm g.edge := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, σ.d₀]
    rw [hd0, g.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  let eSharedSimplex : (LeanFormalizations.Quasicategories.leftJoinExtensions p) _⦋1⦌ :=
    (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋1⦌).symm ⟨Φ, hΦ_inr⟩
  have hFace (i : Fin 2) (k : Edge (if i = 0 then b else a) d)
      (hk : stdSimplex.δ i.castSucc ≫ SSet.yonedaEquiv.symm σ.simplex =
        SSet.yonedaEquiv.symm k.edge) :
      (LeanFormalizations.Quasicategories.leftJoinExtensions p).δ i eSharedSimplex =
        sharedOvercategoryVertex k := by
    apply (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋0⦌).injective
    apply Subtype.ext
    rw [sharedOvercategoryVertex_simplexEquiv_val_aux]
    change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
      ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋1⦌)
        eSharedSimplex).val = _
    rw [Equiv.apply_symm_apply]
    dsimp only [Φ]
    rw [← Category.assoc, joinStdIso_one_zero_δ_castSucc, Category.assoc, hk]
  have hd1 : stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm σ.simplex =
      SSet.yonedaEquiv.symm f.edge := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, σ.d₁]
  have hd0 : stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm σ.simplex =
      SSet.yonedaEquiv.symm g.edge := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, σ.d₀]
  let eShared : Edge (sharedOvercategoryVertex f) (sharedOvercategoryVertex g) :=
    Edge.mk eSharedSimplex (hFace 1 f hd1) (hFace 0 g hd0)
  let e : Edge (overcategoryVertex f) (overcategoryVertex g) :=
    eShared.map (simplicialOvercategoryIsoShared p).inv
  refine ⟨e, ?_⟩
  have hProjComp : (simplicialOvercategoryIsoShared p).inv ≫ simplicialOvercategoryProjection p =
      LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p := by
    rw [← simplicialOvercategoryIsoShared_projection p, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  rw [Edge.map_edge]
  change ((simplicialOvercategoryIsoShared p).inv ≫ simplicialOvercategoryProjection p).app (op ⦋1⦌)
    eSharedSimplex = h.edge
  rw [hProjComp]
  change SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInl
      (Δ[1] : SSet.{u + 1}) Δ[0] ≫
    ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋1⦌)
      eSharedSimplex).val) = h.edge
  rw [Equiv.apply_symm_apply]
  dsimp only [Φ]
  rw [← Category.assoc, joinStdIso_one_zero_inl, stdSimplex.yonedaEquiv_δ_comp,
    Equiv.apply_symm_apply, σ.d₂]

/-- Every edge `e : overcategoryVertex f ⟶ overcategoryVertex g` in `C_{/d}` yields a 2-simplex
`h.CompStruct g f` in `C` whose first edge `h` is the projection of `e`. -/
private theorem exists_compStruct_of_overcategoryEdge {C : SSet.{u + 1}}
    {a b d : C _⦋0⦌} {f : Edge a d} {g : Edge b d}
    (e : Edge (overcategoryVertex f) (overcategoryVertex g)) :
    ∃ (h : Edge a b), Nonempty (h.CompStruct g f) := by
  let p : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const d
  let eShared : Edge (sharedOvercategoryVertex f) (sharedOvercategoryVertex g) :=
    Edge.mk ((simplicialOvercategoryIsoShared p).hom.app (op ⦋1⦌) e.edge)
      (by
        have h1 := (e.map (simplicialOvercategoryIsoShared p).hom).src_eq
        refine h1.trans ?_
        change ((simplicialOvercategoryIsoShared p).inv ≫
          (simplicialOvercategoryIsoShared p).hom).app (op ⦋0⦌) (sharedOvercategoryVertex f) = _
        rw [Iso.inv_hom_id]; rfl)
      (by
        have h0 := (e.map (simplicialOvercategoryIsoShared p).hom).tgt_eq
        refine h0.trans ?_
        change ((simplicialOvercategoryIsoShared p).inv ≫
          (simplicialOvercategoryIsoShared p).hom).app (op ⦋0⦌) (sharedOvercategoryVertex g) = _
        rw [Iso.inv_hom_id]; rfl)
  let Φ : LeanFormalizations.Quasicategories.simplicialJoin (Δ[1] : SSet.{u + 1}) Δ[0] ⟶ C :=
    ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋1⦌) eShared.edge).val
  let σ : C _⦋2⦌ := SSet.yonedaEquiv
    ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 1 0).inv ≫ Φ)
  have hFace (i : Fin 2) :
      C.δ i.castSucc σ = SSet.yonedaEquiv
        ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ Φ) := by
    dsimp only [σ]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    congr 1
    have hNat := joinStdIso_one_zero_δ_castSucc.{u} i
    have hInv : stdSimplex.δ i.castSucc ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 1 0).inv =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) := by
      apply (cancel_mono
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 1 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hNat,
        ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [hInv, Category.assoc]
  have hd1 : C.δ 1 σ = f.edge := by
    change C.δ (1 : Fin 2).castSucc σ = f.edge
    rw [hFace 1]
    have hSrc : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ Φ =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).hom ≫
          SSet.yonedaEquiv.symm f.edge := by
      have := congrArg (fun v ↦
        ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋0⦌) v).val)
        eShared.src_eq
      exact this.trans (sharedOvercategoryVertex_simplexEquiv_val_aux f)
    rw [hSrc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp, Equiv.apply_symm_apply]
  have hd0 : C.δ 0 σ = g.edge := by
    change C.δ (0 : Fin 2).castSucc σ = g.edge
    rw [hFace 0]
    have hTgt : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ Φ =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).hom ≫
          SSet.yonedaEquiv.symm g.edge := by
      have := congrArg (fun v ↦
        ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋0⦌) v).val)
        eShared.tgt_eq
      exact this.trans (sharedOvercategoryVertex_simplexEquiv_val_aux g)
    rw [hTgt, ← Category.assoc, Iso.inv_hom_id, Category.id_comp, Equiv.apply_symm_apply]
  let h : Edge a b := Edge.mk (C.δ 2 σ)
    (by
      have h12 := ConcreteCategory.congr_hom
        (C.δ_comp_δ (n := 0) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl) σ
      change C.δ 1 (C.δ 2 σ) = C.δ 1 (C.δ 1 σ) at h12
      rw [h12, hd1, f.src_eq])
    (by
      have h02 := ConcreteCategory.congr_hom
        (C.δ_comp_δ (n := 0) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)) σ
      change C.δ 0 (C.δ 2 σ) = C.δ 1 (C.δ 0 σ) at h02
      rw [h02, hd0, g.src_eq])
  exact ⟨h, ⟨Edge.CompStruct.mk σ rfl hd0 hd1⟩⟩

/-- Every vertex of `C_{/d}` is of the form `overcategoryVertex f` for some edge `f : c ⟶ d`. -/
private theorem exists_overcategoryVertex_eq_aux {C : SSet.{u + 1}} (d : C _⦋0⦌)
    (v : (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ C)) _⦋0⦌) :
    ∃ (c : C _⦋0⦌) (f : Edge c d), overcategoryVertex f = v := by
  let p : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const d
  let vS := (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) v
  let Ψ := (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋0⦌) vS
  let eMap : (Δ[1] : SSet.{u + 1}) ⟶ C :=
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv ≫ Ψ.val
  have hTgt : C.δ 0 (SSet.yonedaEquiv eMap) = d := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h0 : stdSimplex.δ (0 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
      apply (cancel_mono
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
      exact congrArg stdSimplex.map
        (by decide : SimplexCategory.δ (0 : Fin 2) = AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)
    dsimp only [eMap]
    rw [← Category.assoc, h0, Ψ.property, SSet.yonedaEquiv_const]
  let f : Edge (C.δ 1 (SSet.yonedaEquiv eMap)) d := Edge.mk (SSet.yonedaEquiv eMap) rfl hTgt
  refine ⟨C.δ 1 (SSet.yonedaEquiv eMap), f, ?_⟩
  have hShared : sharedOvercategoryVertex f = vS := by
    apply (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋0⦌).injective
    apply Subtype.ext
    rw [sharedOvercategoryVertex_simplexEquiv_val_aux]
    change (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).hom ≫
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv eMap) = Ψ.val
    rw [Equiv.symm_apply_apply]
    dsimp only [eMap]
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  dsimp only [overcategoryVertex]
  rw [hShared]
  change ((simplicialOvercategoryIsoShared p).hom ≫
    (simplicialOvercategoryIsoShared p).inv).app (op ⦋0⦌) v = v
  rw [Iso.hom_inv_id]; rfl

private def spacesLabelOfSet {Y : SSet.{u}} (S : Set (π₀ Y)) :
    Y ⟶ (discreteKan (ULift.{u} Bool)).obj :=
  open Classical in
  componentLabel Y ≫ (SimplicialObject.const (Type u)).map
    (↾fun c : π₀ Y ↦ ULift.up (decide (c ∈ S)))

private theorem mem_discreteFiber_spacesLabelOfSet_iff {Y : SSet.{u}} (S : Set (π₀ Y))
    (y : Y _⦋0⦌) :
    y ∈ (discreteFiber (spacesLabelOfSet S) ⟨true⟩).obj (op ⦋0⦌) ↔ π₀.mk y ∈ S := by
  classical
  simp [mem_discreteFiber_iff, spacesLabelOfSet, componentLabel]

private theorem range_mapπ₀_discreteFiber_spacesLabelOfSet {Y : SSet.{u}} (S : Set (π₀ Y)) :
    Set.range (mapπ₀ (discreteFiber (spacesLabelOfSet S) ⟨true⟩).ι) = S := by
  ext c
  constructor
  · rintro ⟨x, rfl⟩
    induction x with
    | _ v =>
      rw [mapπ₀_mk]
      exact (mem_discreteFiber_spacesLabelOfSet_iff S v.1).1 v.2
  · intro hc
    induction c with
    | _ y =>
      refine ⟨π₀.mk ⟨y, (mem_discreteFiber_spacesLabelOfSet_iff S y).2 hc⟩, ?_⟩
      rw [mapπ₀_mk]
      rfl

private theorem kanCat_of_vertexEquiv (K : spaces.{u} _⦋0⦌)
    [hK : (spaces.vertexEquiv K).obj.KanComplex] :
    spaces.ofKan (KanCat.of (spaces.vertexEquiv K).obj) = K := by
  have hEq : KanCat.of (spaces.vertexEquiv K).obj = spaces.vertexEquiv K :=
    ObjectProperty.FullSubcategory.ext rfl
  rw [hEq]
  exact spaces.vertexEquiv.symm_apply_apply K

private def spacesSliceSubterminalOfSet (K : spaces.{u} _⦋0⦌)
    (S : Set (π₀ (spaces.vertexEquiv K).obj)) :
    SubterminalClass (simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) := by
  let Y := (spaces.vertexEquiv K).obj
  let : Y.KanComplex := (spaces.vertexEquiv K).property
  let χ := spacesLabelOfSet S
  let eRaw := spacesEdge (discreteFiber χ ⟨true⟩).ι
  let e : Edge (spaces.ofKan (KanCat.of (discreteFiber χ ⟨true⟩ : SSet.{u}))) K :=
    Edge.mk eRaw.edge eRaw.src_eq (eRaw.tgt_eq.trans (kanCat_of_vertexEquiv K))
  have hMono : IsMonomorphism e :=
    isMonomorphism_of_edge_val_eq (e₁ := e) (e₂ := eRaw) rfl
      (isMonomorphism_spacesEdge_discreteFiber_ι χ ⟨true⟩)
  exact subterminalClassMk ⟨overcategoryVertex e,
    (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) e).1 hMono⟩

private theorem spacesSliceSubterminalOfSet_le_iff (K : spaces.{u} _⦋0⦌)
    [(simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory]
    (S₁ S₂ : Set (π₀ (spaces.vertexEquiv K).obj)) :
    spacesSliceSubterminalOfSet K S₁ ≤ spacesSliceSubterminalOfSet K S₂ ↔ S₁ ≤ S₂ := by
  let Y := (spaces.vertexEquiv K).obj
  let : Y.KanComplex := (spaces.vertexEquiv K).property
  let χ₁ := spacesLabelOfSet S₁
  let χ₂ := spacesLabelOfSet S₂
  let e₁ : Edge (spaces.ofKan (KanCat.of (discreteFiber χ₁ ⟨true⟩ : SSet.{u}))) K :=
    Edge.mk (spacesEdge (discreteFiber χ₁ ⟨true⟩).ι).edge
      (spacesEdge _).src_eq ((spacesEdge _).tgt_eq.trans (kanCat_of_vertexEquiv K))
  let e₂ : Edge (spaces.ofKan (KanCat.of (discreteFiber χ₂ ⟨true⟩ : SSet.{u}))) K :=
    Edge.mk (spacesEdge (discreteFiber χ₂ ⟨true⟩).ι).edge
      (spacesEdge _).src_eq ((spacesEdge _).tgt_eq.trans (kanCat_of_vertexEquiv K))
  dsimp only [spacesSliceSubterminalOfSet]
  rw [subterminalClassMk_le_iff]
  change Nonempty (Edge (overcategoryVertex e₁) (overcategoryVertex e₂)) ↔ S₁ ⊆ S₂
  constructor
  · rintro ⟨eOver⟩
    obtain ⟨h, ⟨σ⟩⟩ := exists_compStruct_of_overcategoryEdge eOver
    have hCompπ₀ := mapπ₀_spacesHom_comp σ
    have heMap (S : Set (π₀ Y))
        (eS : Edge (spaces.ofKan (KanCat.of (discreteFiber (spacesLabelOfSet S) ⟨true⟩ : SSet.{u}))) K)
        (heS : eS.edge = (spacesEdge (discreteFiber (spacesLabelOfSet S) ⟨true⟩).ι).edge) :
        Set.range (mapπ₀ (spacesHom eS).hom) = S := by
      have hK := kanCat_of_vertexEquiv K
      let eS' : Edge (spaces.ofKan (KanCat.of (discreteFiber (spacesLabelOfSet S) ⟨true⟩ : SSet.{u})))
          (spaces.ofKan (KanCat.of Y)) :=
        spacesEdge (discreteFiber (spacesLabelOfSet S) ⟨true⟩).ι
      have hHomEq : (spacesHom eS).hom = (spacesHom eS').hom := by
        have hEqK : KanCat.of Y = spaces.vertexEquiv K :=
          ObjectProperty.FullSubcategory.ext rfl
        have hEdgeEq : eS = Edge.mk eS'.edge eS'.src_eq (eS'.tgt_eq.trans hK) :=
          Edge.ext heS
        -- Compare via `spacesEdgeMap` after transporting `hK`
        have hHomCast : ∀ {x y₁ y₂ : spaces.{u} _⦋0⦌} (hy : y₁ = y₂) (a : Edge x y₁)
            (b : Edge x y₂), a.edge = b.edge →
            (spacesHom a).hom = (spacesHom b).hom ≫
              (eqToIso (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hy)).inv := by
          rintro x y₁ _ rfl a b hab
          obtain rfl : a = b := Edge.ext hab
          simp
        have h1 := hHomCast hK eS' eS heS.symm
        have h2 : (eqToIso (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hK)).inv = 𝟙 Y := by
          change eqToHom (rfl : Y = Y) = 𝟙 Y
          exact eqToHom_refl Y rfl
        rw [h2, Category.comp_id] at h1
        exact h1.symm
      rw [hHomEq]
      have hSE : (spacesHom eS').hom = (discreteFiber (spacesLabelOfSet S) ⟨true⟩).ι := by
        let ιS : KanCat.of (discreteFiber (spacesLabelOfSet S) ⟨true⟩ : SSet.{u}) ⟶ KanCat.of Y :=
          ObjectProperty.homMk (discreteFiber (spacesLabelOfSet S) ⟨true⟩).ι
        have hEqEdge : eS' = spacesEdgeOfHom ιS :=
          spacesEdge_eq_spacesEdgeOfHom (discreteFiber (spacesLabelOfSet S) ⟨true⟩).ι
        rw [hEqEdge]
        exact congrArg
          (fun φ : KanCat.of (discreteFiber (spacesLabelOfSet S) ⟨true⟩ : SSet.{u}) ⟶ KanCat.of Y ↦
            φ.hom)
          (spacesHom_spacesEdgeOfHom ιS)
      rw [hSE]
      exact range_mapπ₀_discreteFiber_spacesLabelOfSet S
    rw [← heMap S₁ e₁ rfl, ← heMap S₂ e₂ rfl]
    rintro c ⟨x, rfl⟩
    have hApp := congrFun hCompπ₀ x
    rw [← hApp]
    exact ⟨mapπ₀ (spacesHom h).hom x, (mapπ₀_comp_apply _ _ x).symm⟩
  · intro hSub
    have hLe : discreteFiber χ₁ ⟨true⟩ ≤ discreteFiber χ₂ ⟨true⟩ := by
      intro ⟨n⟩ σ hσ
      rw [mem_discreteFiber_iff_vertex] at hσ ⊢
      exact (mem_discreteFiber_spacesLabelOfSet_iff S₂ _).2
        (hSub ((mem_discreteFiber_spacesLabelOfSet_iff S₁ _).1 hσ))
    let inc : (discreteFiber χ₁ ⟨true⟩ : SSet.{u}) ⟶ (discreteFiber χ₂ ⟨true⟩ : SSet.{u}) :=
      Subcomplex.homOfLE hLe
    have hFac : inc ≫ (discreteFiber χ₂ ⟨true⟩).ι = (discreteFiber χ₁ ⟨true⟩).ι :=
      Subcomplex.homOfLE_ι hLe
    let σRaw := spacesEdgeCompStruct inc (discreteFiber χ₂ ⟨true⟩).ι
    have hσ1 : spaces.{u}.δ 1 σRaw.simplex = e₁.edge := by
      rw [σRaw.d₁, hFac]
      rfl
    let σ : (spacesEdge inc).CompStruct e₂ e₁ :=
      Edge.CompStruct.mk σRaw.simplex σRaw.d₂ σRaw.d₀ hσ1
    obtain ⟨eOver, -⟩ := exists_overcategoryEdge_of_compStruct σ
    exact ⟨eOver⟩

private theorem spacesSliceSubterminalOfSet_surjective (K : spaces.{u} _⦋0⦌) :
    Function.Surjective (spacesSliceSubterminalOfSet K) := by
  let Y := (spaces.vertexEquiv K).obj
  let : Y.KanComplex := (spaces.vertexEquiv K).property
  have hK := kanCat_of_vertexEquiv K
  intro u
  induction u using Quotient.inductionOn with
  | h v =>
    obtain ⟨x, f, hfEq⟩ := exists_overcategoryVertex_eq_aux K v.1
    have hfMono : IsMonomorphism f :=
      (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) f).2 (hfEq.symm ▸ v.2)
    let X := (spaces.vertexEquiv x).obj
    let : X.KanComplex := (spaces.vertexEquiv x).property
    have hX := kanCat_of_vertexEquiv x
    let f' : Edge (spaces.ofKan (KanCat.of X)) (spaces.ofKan (KanCat.of Y)) :=
      Edge.mk f.edge (f.src_eq.trans hX.symm) (f.tgt_eq.trans hK.symm)
    have hf'Mono : IsMonomorphism f' :=
      isMonomorphism_of_edge_val_eq (e₁ := f') (e₂ := f) rfl hfMono
    obtain ⟨φ, χ, g, hφ, hg, hgInv⟩ := (isMonomorphism_spaces_iff_exists_discreteFiber f').1 hf'Mono
    let S : Set (π₀ Y) := { c | discreteLabelComponents χ ⟨true⟩ c }
    have hFibEq : discreteFiber χ ⟨true⟩ = discreteFiber (spacesLabelOfSet S) ⟨true⟩ := by
      ext ⟨n⟩ σ
      rw [mem_discreteFiber_iff_vertex χ, mem_discreteFiber_iff_vertex (spacesLabelOfSet S),
        mem_discreteFiber_spacesLabelOfSet_iff]
      rfl
    let isoFib : (discreteFiber χ ⟨true⟩ : SSet.{u}) ≅
        (discreteFiber (spacesLabelOfSet S) ⟨true⟩ : SSet.{u}) :=
      eqToIso (congrArg (fun A : Y.Subcomplex ↦ (A : SSet.{u})) hFibEq)
    have hIsoι : isoFib.hom ≫ (discreteFiber (spacesLabelOfSet S) ⟨true⟩).ι =
        (discreteFiber χ ⟨true⟩).ι := by
      have hGen : ∀ {A B : Y.Subcomplex} (h : A = B),
          (eqToIso (congrArg (fun C : Y.Subcomplex ↦ (C : SSet.{u})) h)).hom ≫ B.ι = A.ι := by
        rintro A _ rfl; simp
      exact hGen hFibEq
    let g' : X ⟶ (discreteFiber (spacesLabelOfSet S) ⟨true⟩ : SSet.{u}) := g ≫ isoFib.hom
    have hg' : g' ≫ (discreteFiber (spacesLabelOfSet S) ⟨true⟩).ι = φ := by
      dsimp only [g']
      rw [Category.assoc, hIsoι, hg]
    have hg'Inv : HasSimplicialHomotopyInverse g' :=
      hasSimplicialHomotopyInverse_comp_of_kan hgInv (hasSimplicialHomotopyInverse_of_isIso isoFib.hom)
    let eS : Edge (spaces.ofKan (KanCat.of (discreteFiber (spacesLabelOfSet S) ⟨true⟩ : SSet.{u}))) K :=
      Edge.mk (spacesEdge (discreteFiber (spacesLabelOfSet S) ⟨true⟩).ι).edge
        (spacesEdge _).src_eq ((spacesEdge _).tgt_eq.trans hK)
    let gEdge : Edge x (spaces.ofKan (KanCat.of (discreteFiber (spacesLabelOfSet S) ⟨true⟩ : SSet.{u}))) :=
      Edge.mk (spacesEdge g').edge ((spacesEdge g').src_eq.trans hX) (spacesEdge g').tgt_eq
    let σRaw := spacesEdgeCompStruct g' (discreteFiber (spacesLabelOfSet S) ⟨true⟩).ι
    have hσ1 : spaces.{u}.δ 1 σRaw.simplex = f.edge := by
      rw [σRaw.d₁, hg', hφ]
      rfl
    let σ : gEdge.CompStruct eS f := Edge.CompStruct.mk σRaw.simplex σRaw.d₂ σRaw.d₀ hσ1
    obtain ⟨eOver, heOver⟩ := exists_overcategoryEdge_of_compStruct σ
    have hIsoProj : IsIso (HomotopyCategory.homMk
        (eOver.map (simplicialOvercategoryProjection
          (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})))) := by
      let A : KanCat.{u} := KanCat.of X
      let B : KanCat.{u} := KanCat.of (discreteFiber (spacesLabelOfSet S) ⟨true⟩ : SSet.{u})
      let gHom : A ⟶ B := ObjectProperty.homMk g'
      have hIsoG' : IsIso (HomotopyCategory.homMk (spacesEdgeOfHom gHom)) :=
        isIso_homMk_spacesEdgeOfHom gHom hg'Inv
      have hEdgeEq : (eOver.map (simplicialOvercategoryProjection
          (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))).edge =
          (spacesEdgeOfHom gHom).edge :=
        heOver.trans (congrArg Edge.edge (spacesEdge_eq_spacesEdgeOfHom g'))
      exact isIso_homMk_of_edge_val_eq hEdgeEq hIsoG'
    have hIsoOver : IsIso (HomotopyCategory.homMk eOver) :=
      isIso_homMk_of_isRightFibration _ (isRightFibration_simplicialOvercategoryProjection _)
        eOver hIsoProj
    refine ⟨S, ?_⟩
    exact ((subterminalClassMk_eq_iff _ _).2 ⟨(asIso (HomotopyCategory.homMk eOver)).symm ≪≫
      eqToIso (congrArg HomotopyCategory.mk hfEq)⟩)

/-- **Classification of subterminal objects in a space-slice ∞-topos.**
For every space `K : spaces.{u} _⦋0⦌`, the poset `Sub(1_{𝒮_{/K}})` of subterminal objects of the
slice ∞-topos `𝒮_{/K}` is canonically order-isomorphic to the power set `Set (π₀ K)` of path
components of `K`. -/
def spacesSliceSubterminalOrderIso (K : spaces.{u} _⦋0⦌)
    [(simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory] :
    SubterminalClass (simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) ≃o
      Set (π₀ (spaces.vertexEquiv K).obj) := by
  exact (OrderIso.ofRelIsoLT
    { toEquiv := Equiv.ofBijective (spacesSliceSubterminalOfSet K)
        ⟨fun _ _ h ↦ le_antisymm
          ((spacesSliceSubterminalOfSet_le_iff K _ _).1 h.le)
          ((spacesSliceSubterminalOfSet_le_iff K _ _).1 h.ge),
          spacesSliceSubterminalOfSet_surjective K⟩
      map_rel_iff' := by
        intro a b
        change spacesSliceSubterminalOfSet K a < spacesSliceSubterminalOfSet K b ↔ a < b
        rw [lt_iff_le_not_ge, lt_iff_le_not_ge,
          spacesSliceSubterminalOfSet_le_iff, spacesSliceSubterminalOfSet_le_iff] }).symm

end SpacesSliceSubterminals

section ClosedEmbeddingExtraction

private theorem exists_homotopyInverse_catEquiv {A B : SSet.{u + 1}} [A.Quasicategory]
    [B.Quasicategory] {e : A ⟶ B} (he : SSet.categoricalEquivalences e) :
    ∃ e' : B ⟶ A, SSet.categoricalEquivalences e' ∧ AreHomotopic (e ≫ e') (𝟙 A) ∧
      AreHomotopic (e' ≫ e) (𝟙 B) := by
  obtain ⟨e', h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  exact ⟨e', (categoricalEquivalences_iff_exists_inverse e').2 ⟨e, h₂, h₁⟩,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂⟩

private theorem nonempty_hom_of_catEquiv_map {A B : SSet.{u + 1}} [A.Quasicategory]
    [B.Quasicategory] {e : A ⟶ B} (he : SSet.categoricalEquivalences e) {x y : A _⦋0⦌}
    (h : Nonempty (Edge (e.app (op ⦋0⦌) x) (e.app (op ⦋0⦌) y))) :
    Nonempty (Edge x y) := by
  obtain ⟨e', _, h₁, _⟩ := exists_homotopyInverse_catEquiv he
  obtain ⟨α⟩ := h₁.nonempty_mapHomotopyCategory_iso
  obtain ⟨f⟩ := h
  let φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y :=
    (α.app (HomotopyCategory.mk x)).inv ≫
      (mapHomotopyCategory e').map (HomotopyCategory.homMk f) ≫
      (α.app (HomotopyCategory.mk y)).hom
  obtain ⟨g, -⟩ := exists_edge_of_homotopyCategory_hom φ
  exact ⟨g⟩

private theorem nonempty_iso_of_catEquiv_map {A B : SSet.{u + 1}} [A.Quasicategory]
    [B.Quasicategory] {e : A ⟶ B} (he : SSet.categoricalEquivalences e) {x y : A _⦋0⦌}
    (h : Nonempty (HomotopyCategory.mk (e.app (op ⦋0⦌) x) ≅
      HomotopyCategory.mk (e.app (op ⦋0⦌) y))) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  obtain ⟨e', _, h₁, _⟩ := exists_homotopyInverse_catEquiv he
  obtain ⟨α⟩ := h₁.nonempty_mapHomotopyCategory_iso
  obtain ⟨iso⟩ := h
  exact ⟨(α.app (HomotopyCategory.mk x)).symm ≪≫
    (mapHomotopyCategory e').mapIso iso ≪≫
    α.app (HomotopyCategory.mk y)⟩

private theorem isLeftExact_of_geometricMorphism_pushforward {X Y : SSet.{u + 1}}
    (g : GeometricMorphism.{u, u + 1} X Y) : IsLeftExact g.pushforward := by
  let : X.Quasicategory := g.sourceTopos.quasicategory
  let : Y.Quasicategory := g.targetTopos.quasicategory
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams
    g.sourceTopos.admitsFiniteColimits_op g.pushforward).2 fun K _ q hq ↦
    g.adjunction.isLimitDiagram_comp q hq

private theorem geometricMorphism_subterminalClassMap_gc {X Y : SSet.{u + 1}}
    [X.Quasicategory] [Y.Quasicategory] (g : GeometricMorphism.{u, u + 1} X Y) :
    GaloisConnection
      (ClosedSubtoposPullback.subterminalClassMap g.leftExact
        (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
          g.targetTopos.admitsFiniteColimits_op K p))
      (ClosedSubtoposPullback.subterminalClassMap (isLeftExact_of_geometricMorphism_pushforward g)
        (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
          g.sourceTopos.admitsFiniteColimits_op K p)) := by
  obtain ⟨adj⟩ := g.adjunction.nonempty_adjunction
  intro y x
  induction y using Quotient.inductionOn with
  | h u =>
    induction x using Quotient.inductionOn with
    | h v =>
      change ClosedSubtoposPullback.subterminalClassMap g.leftExact _ (subterminalClassMk u) ≤
          subterminalClassMk v ↔
        subterminalClassMk u ≤ ClosedSubtoposPullback.subterminalClassMap
          (isLeftExact_of_geometricMorphism_pushforward g) _ (subterminalClassMk v)
      rw [ClosedSubtoposPullback.subterminalClassMap_mk,
        ClosedSubtoposPullback.subterminalClassMap_mk,
        subterminalClassMk_le_iff, subterminalClassMk_le_iff]
      constructor
      · rintro ⟨e⟩
        let φ : HomotopyCategory.mk u.1 ⟶
            (mapHomotopyCategory g.pushforward).obj (HomotopyCategory.mk v.1) :=
          adj.homEquiv (HomotopyCategory.mk u.1) (HomotopyCategory.mk v.1) (HomotopyCategory.homMk e)
        obtain ⟨e', -⟩ := exists_edge_of_homotopyCategory_hom φ
        exact ⟨e'⟩
      · rintro ⟨e⟩
        let φ : (mapHomotopyCategory g.inverseImage).obj (HomotopyCategory.mk u.1) ⟶
            HomotopyCategory.mk v.1 :=
          (adj.homEquiv (HomotopyCategory.mk u.1) (HomotopyCategory.mk v.1)).symm
            (HomotopyCategory.homMk e)
        obtain ⟨e', -⟩ := exists_edge_of_homotopyCategory_hom φ
        exact ⟨e'⟩

private theorem geometricMorphism_subterminalClassMap_top {X Y : SSet.{u + 1}}
    [X.Quasicategory] [Y.Quasicategory]
    (g : GeometricMorphism.{u, u + 1} X Y) (tY : SubterminalClass Y)
    (htY : ∀ y : SubterminalClass Y, y ≤ tY) :
    ∀ x : SubterminalClass X,
      x ≤ ClosedSubtoposPullback.subterminalClassMap g.leftExact
        (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
          g.targetTopos.admitsFiniteColimits_op K p) tY := by
  have hFinLimY : ∀ ⦃K : SSet.{u + 1}⦄, K.Finite → ∀ p : K ⟶ Y, ∃ c, IsInfinityLimit p c :=
    fun _ _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      g.targetTopos.admitsFiniteColimits_op _ p
  let p0 := (Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u + 1}))).to Y
  obtain ⟨v0, hv0⟩ := hFinLimY (by infer_instance) p0
  have := isIso_simplicialOvercategoryProjection_of_isInitial Subcomplex.isInitialBot p0
  let t : Y _⦋0⦌ := (simplicialOvercategoryProjection p0).app (op ⦋0⦌) v0
  have ht : IsTruncatedObject (-2) t := (isTruncatedObject_neg_two_iff_isFinal _).2
    (hv0.map_iso (asIso (simplicialOvercategoryProjection p0)))
  have htSub : IsTruncatedObject (-1) t := ht.mono (by decide)
  have htEq : subterminalClassMk ⟨t, htSub⟩ = tY := by
    apply le_antisymm (htY _)
    induction tY using Quotient.inductionOn with
    | h u =>
      obtain ⟨T⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1 ht).isTerminal_homotopyCategory
      obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom (T.from (HomotopyCategory.mk u.1))
      exact (subterminalClassMk_le_iff u ⟨t, htSub⟩).2 ⟨e⟩
  have hgt : IsTruncatedObject (-2) (g.inverseImage.app (op ⦋0⦌) t) :=
    g.leftExact.isTruncatedObject_map hFinLimY (-2) ht
  obtain ⟨TX⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1 hgt).isTerminal_homotopyCategory
  intro x
  rw [← htEq, ClosedSubtoposPullback.subterminalClassMap_mk]
  induction x using Quotient.inductionOn with
  | h w =>
    obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom (TX.from (HomotopyCategory.mk w.1))
    exact (subterminalClassMk_le_iff w _).2 ⟨e⟩

private theorem geometricMorphism_subterminalClassMap_inf {X Y : SSet.{u + 1}}
    [X.Quasicategory] [Y.Quasicategory]
    (g : GeometricMorphism.{u, u + 1} X Y) {a b m : SubterminalClass Y}
    (hm : ∀ z : SubterminalClass Y, z ≤ a → z ≤ b → z ≤ m) :
    let gL := ClosedSubtoposPullback.subterminalClassMap g.leftExact
      (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
        g.targetTopos.admitsFiniteColimits_op K p)
    ∀ w : SubterminalClass X, w ≤ gL a → w ≤ gL b → w ≤ gL m := by
  have hFinLimY : ∀ ⦃K : SSet.{u + 1}⦄, K.Finite → ∀ p : K ⟶ Y, ∃ c, IsInfinityLimit p c :=
    fun _ _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      g.targetTopos.admitsFiniteColimits_op _ p
  let p0 := (Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u + 1}))).to Y
  obtain ⟨v0, hv0⟩ := hFinLimY (by infer_instance) p0
  have := isIso_simplicialOvercategoryProjection_of_isInitial Subcomplex.isInitialBot p0
  let t : Y _⦋0⦌ := (simplicialOvercategoryProjection p0).app (op ⦋0⦌) v0
  have ht : IsTruncatedObject (-2) t := (isTruncatedObject_neg_two_iff_isFinal _).2
    (hv0.map_iso (asIso (simplicialOvercategoryProjection p0)))
  obtain ⟨TY⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1 ht).isTerminal_homotopyCategory
  have hgt : IsTruncatedObject (-2) (g.inverseImage.app (op ⦋0⦌) t) :=
    g.leftExact.isTruncatedObject_map hFinLimY (-2) ht
  obtain ⟨TX⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1 hgt).isTerminal_homotopyCategory
  intro gL w hwa hwb
  induction a using Quotient.inductionOn with
  | h ua =>
    induction b using Quotient.inductionOn with
    | h ub =>
      induction w using Quotient.inductionOn with
      | h uw =>
        obtain ⟨fa, -⟩ := exists_edge_of_homotopyCategory_hom (TY.from (HomotopyCategory.mk ua.1))
        obtain ⟨fb, -⟩ := exists_edge_of_homotopyCategory_hom (TY.from (HomotopyCategory.mk ub.1))
        obtain ⟨A, hA⟩ := exists_isMonoPullbackSquare
          (isCartesianFibration_arrowTarget_iff_cospanLimits.2 (hFinLimY (by infer_instance))) fa fb
        have hfbMono : IsMonomorphism fb :=
          (isTruncatedObject_source_iff_isTruncatedMorphism
            (ht.mono (by decide : (-2 : ℤ) ≤ -1)) fb).1 ub.2
        have hPBMono : IsMonomorphism (pullbackEdge hA) := isMonomorphism_pullbackEdge hA hfbMono
        let pY := (LeanFormalizations.Quasicategories.arrowEndpoint Y 0).app (op ⦋0⦌)
          (pullbackVertex A)
        have hpY : IsTruncatedObject (-1) pY :=
          (isTruncatedObject_source_iff_isTruncatedMorphism ua.2 (pullbackEdge hA)).2 hPBMono
        have hpLeA : subterminalClassMk ⟨pY, hpY⟩ ≤ subterminalClassMk ua :=
          (subterminalClassMk_le_iff _ _).2 ⟨pullbackEdge hA⟩
        have hpLeB : subterminalClassMk ⟨pY, hpY⟩ ≤ subterminalClassMk ub := by
          obtain ⟨k, -⟩ := exists_pullback_square hA
          obtain ⟨ek, -⟩ := exists_edge_of_homotopyCategory_hom k
          exact (subterminalClassMk_le_iff _ _).2 ⟨ek⟩
        have hpLeM : subterminalClassMk ⟨pY, hpY⟩ ≤ m := hm _ hpLeA hpLeB
        have hwa' : Nonempty (Edge uw.1 (g.inverseImage.app (op ⦋0⦌) ua.1)) :=
          (subterminalClassMk_le_iff _ _).1 hwa
        have hwb' : Nonempty (Edge uw.1 (g.inverseImage.app (op ⦋0⦌) ub.1)) :=
          (subterminalClassMk_le_iff _ _).1 hwb
        obtain ⟨ewa⟩ := hwa'
        obtain ⟨ewb⟩ := hwb'
        have hA' := mapPullbackSquare hA g.leftExact
        obtain ⟨χ, -⟩ := exists_lift_of_isPullbackSquare hA'
          (HomotopyCategory.homMk ewa) (HomotopyCategory.homMk ewb) (TX.hom_ext _ _)
        have hSrcEq :
            (LeanFormalizations.Quasicategories.arrowEndpoint X 0).app (op ⦋0⦌)
              (pullbackVertex (A ≫ (ihom Δ[1]).map g.inverseImage)) =
            g.inverseImage.app (op ⦋0⦌) pY :=
          (pullbackEdge hA').src_eq.symm.trans
            ((congrArg (X.δ 1) (pullbackEdge_map_edge hA g.leftExact).symm).trans
              ((pullbackEdge hA).map g.inverseImage).src_eq)
        obtain ⟨eLift, -⟩ := exists_edge_of_homotopyCategory_hom
          (χ ≫ eqToHom (congrArg HomotopyCategory.mk hSrcEq))
        have hwLeP : subterminalClassMk uw ≤ gL (subterminalClassMk ⟨pY, hpY⟩) :=
          (subterminalClassMk_le_iff _ _).2 ⟨eLift⟩
        exact hwLeP.trans (gL.monotone hpLeM)

set_option maxHeartbeats 600000 in
/-- **Closed-embedding extraction for sheaf ∞-topoi equivalent to a limit of space-slice topoi.**
If `X` is a small `T₁` topological space and `Shv(X)` is categorically equivalent to the apex of a
preserved `RTop` limit cone over a diagram whose stages are categorically equivalent to space-slice
∞-topoi `𝒮_{/S k}`, then `X` admits a closed embedding into the product `∏ k, π₀(S k)` of discrete
spaces. -/
theorem exists_closedEmbedding_of_categoricalEquivalence_sliceLimitCone
    (X : Type (u + 1)) [TopologicalSpace X] [T1Space X] [Small.{u} X]
    {K : SSet.{u + 2}} {D : K ⟶ (rTop.{u} : SSet.{u + 2})}
    (P : CofilteredRTopLimitCone D)
    (S : K _⦋0⦌ → spaces.{u} _⦋0⦌)
    (hStage : ∀ k : K _⦋0⦌,
      ∃ f : vertexCarrier (D.app (op ⦋0⦌) k).1 ⟶
          simplicialOvercategory (SSet.const (S k) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}),
        SSet.categoricalEquivalences f)
    (e : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ⟶ vertexCarrier P.apex.1)
    (he : SSet.categoricalEquivalences e) :
    ∃ q : X → ∀ k : K _⦋0⦌, π₀ (spaces.vertexEquiv (S k)).obj,
      @Topology.IsClosedEmbedding _ _ _ (Pi.topologicalSpace (t₂ := fun _ ↦ ⊥)) q := by
  let : ∀ k : K _⦋0⦌, TopologicalSpace (π₀ (spaces.vertexEquiv (S k)).obj) := fun _ ↦ ⊥
  have : ∀ k : K _⦋0⦌, DiscreteTopology (π₀ (spaces.vertexEquiv (S k)).obj) := fun _ ↦ ⟨rfl⟩
  let : ∀ k : K _⦋0⦌,
      (simplicialOvercategory (SSet.const (S k) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
    fun _ ↦ quasicategory_simplicialOvercategory _
  let hShvTopos := isInfinityTopos_sheavesOfSpace X
  let hApexTopos := isInfinityTopos_of_mem_rTop P.apex
  let : (vertexCarrier P.apex.1).Quasicategory := hApexTopos.quasicategory
  obtain ⟨φ, hφ_eq, -⟩ :=
    EtaleSliceFibration.isEtaleRightGeometricMorphism_of_categoricalEquivalences
      hShvTopos hApexTopos he
  -- Choose stage pushforward geometric morphisms and stage slice equivalences
  have hStageData : ∀ k : K _⦋0⦌,
      ∃ (pk : GeometricMorphism.{u, u + 1} (vertexCarrier P.apex.1)
          (vertexCarrier (D.app (op ⦋0⦌) k).1))
        (fk : vertexCarrier (D.app (op ⦋0⦌) k).1 ⟶
          simplicialOvercategory (SSet.const (S k) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
        (ψk : GeometricMorphism.{u, u + 1} (vertexCarrier (D.app (op ⦋0⦌) k).1)
          (simplicialOvercategory (SSet.const (S k) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))),
        pk.pushforward = ToposShape.edgePushforward (P.leg k) ∧
        SSet.categoricalEquivalences fk ∧
        ψk.pushforward = fk := by
    intro k
    obtain ⟨pk, hpk⟩ := ToposShape.exists_geometricMorphism_pushforward_eq (P.leg k)
    obtain ⟨fk, hfk⟩ := hStage k
    obtain ⟨ψk, hψk, -⟩ :=
      EtaleSliceFibration.isEtaleRightGeometricMorphism_of_categoricalEquivalences
        (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k))
        (isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces.{u} (S k)) hfk
    exact ⟨pk, fk, ψk, hpk, hfk, hψk⟩
  choose pk fk ψk hpk hfk hψk using hStageData
  let gk : ∀ k : K _⦋0⦌,
      GeometricMorphism.{u, u + 1} (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
        (simplicialOvercategory (SSet.const (S k) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) :=
    fun k ↦ (φ.comp (pk k)).comp (ψk k)
  have hgk_push (k : K _⦋0⦌) :
      (gk k).pushforward = (e ≫ ToposShape.edgePushforward (P.leg k)) ≫ fk k := by
    dsimp only [gk, GeometricMorphism.comp]
    rw [hφ_eq, hpk k, hψk k]
  let Dk (k : K _⦋0⦌) := π₀ (spaces.vertexEquiv (S k)).obj
  let isoX := SpaceSheafSubterminalOpens.opensOrderIso X
  let isoK (k : K _⦋0⦌) := spacesSliceSubterminalOrderIso (S k)
  let gL (k : K _⦋0⦌) := ClosedSubtoposPullback.subterminalClassMap (gk k).leftExact
    (fun J _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      (gk k).targetTopos.admitsFiniteColimits_op J p)
  let gR (k : K _⦋0⦌) := ClosedSubtoposPullback.subterminalClassMap
    (isLeftExact_of_geometricMorphism_pushforward (gk k))
    (fun J _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      (gk k).sourceTopos.admitsFiniteColimits_op J p)
  let Lk (k : K _⦋0⦌) : Set (Dk k) →o Opens X :=
    ⟨fun A ↦ isoX.symm (gL k ((isoK k).symm A)),
      fun _ _ h ↦ isoX.symm.monotone ((gL k).monotone ((isoK k).symm.monotone h))⟩
  let Rk (k : K _⦋0⦌) : Opens X →o Set (Dk k) :=
    ⟨fun W ↦ isoK k (gR k (isoX W)),
      fun _ _ h ↦ (isoK k).monotone ((gR k).monotone (isoX.monotone h))⟩
  have hGC (k : K _⦋0⦌) : GaloisConnection (Lk k) (Rk k) := by
    intro A W
    change isoX.symm (gL k ((isoK k).symm A)) ≤ W ↔ A ≤ isoK k (gR k (isoX W))
    rw [OrderIso.symm_apply_le, ← OrderIso.symm_apply_le (isoK k)]
    exact geometricMorphism_subterminalClassMap_gc (gk k) _ _
  have hTop (k : K _⦋0⦌) : Lk k Set.univ = ⊤ := by
    apply le_antisymm le_top
    change ⊤ ≤ isoX.symm (gL k ((isoK k).symm Set.univ))
    rw [OrderIso.le_symm_apply]
    exact geometricMorphism_subterminalClassMap_top (gk k) ((isoK k).symm Set.univ)
      (fun y ↦ (isoK k).le_symm_apply.2 (Set.subset_univ _)) _
  have hInter (k : K _⦋0⦌) (A B : Set (Dk k)) : Lk k (A ∩ B) = Lk k A ⊓ Lk k B := by
    apply le_antisymm
    · exact le_inf ((Lk k).monotone Set.inter_subset_left) ((Lk k).monotone Set.inter_subset_right)
    · change Lk k A ⊓ Lk k B ≤ isoX.symm (gL k ((isoK k).symm (A ∩ B)))
      rw [OrderIso.le_symm_apply]
      refine geometricMorphism_subterminalClassMap_inf (gk k)
        (a := (isoK k).symm A) (b := (isoK k).symm B) ?_ (isoX (Lk k A ⊓ Lk k B)) ?_ ?_
      · intro z hzA hzB
        rw [OrderIso.le_symm_apply] at hzA hzB ⊢
        exact Set.subset_inter hzA hzB
      · exact (OrderIso.le_symm_apply isoX).1 inf_le_left
      · exact (OrderIso.le_symm_apply isoX).1 inf_le_right
  -- Extract the continuous coordinate maps `qk k : X → Dk k`
  have hCover (k : K _⦋0⦌) (x : X) : ∃! d : Dk k, x ∈ Lk k {d} := by
    have hUnion : (⨆ d : Dk k, Lk k {d}) = ⊤ := by
      rw [← (hGC k).l_iSup]
      have hU : (⨆ d : Dk k, ({d} : Set (Dk k))) = Set.univ := by
        ext d; simp
      rw [hU, hTop k]
    have hxTop : x ∈ (⨆ d : Dk k, Lk k {d}) := by rw [hUnion]; trivial
    obtain ⟨d, hxd⟩ := Opens.mem_iSup.1 hxTop
    refine ⟨d, hxd, fun d' hxd' ↦ ?_⟩
    by_contra hne
    have hEmpty : ({d'} ∩ {d} : Set (Dk k)) = ∅ := Set.singleton_inter_eq_empty.2 hne
    have hBot : Lk k {d'} ⊓ Lk k {d} = ⊥ := by
      rw [← hInter k, hEmpty]
      exact (hGC k).l_bot
    have hxBot : x ∈ (⊥ : Opens X) := by
      rw [← hBot]
      exact ⟨hxd', hxd⟩
    exact hxBot
  let qk (k : K _⦋0⦌) (x : X) : Dk k := Classical.choose (hCover k x)
  have hqk_mem (k : K _⦋0⦌) (x : X) : x ∈ Lk k {qk k x} :=
    (Classical.choose_spec (hCover k x)).1
  have hqk_eq_iff (k : K _⦋0⦌) (x : X) (d : Dk k) : qk k x = d ↔ x ∈ Lk k {d} :=
    ⟨fun h ↦ h ▸ hqk_mem k x, fun h ↦ ((Classical.choose_spec (hCover k x)).2 d h).symm⟩
  have hqk_preimage (k : K _⦋0⦌) (A : Set (Dk k)) : qk k ⁻¹' A = (Lk k A : Set X) := by
    have hA : A = ⨆ d : Dk k, ⨆ (_ : d ∈ A), ({d} : Set (Dk k)) := by
      ext d; simp
    have hL : Lk k A = ⨆ d : Dk k, ⨆ (_ : d ∈ A), Lk k {d} := by
      conv_lhs => rw [hA]
      rw [(hGC k).l_iSup]
      congr 1; funext d
      exact (hGC k).l_iSup
    ext x
    constructor
    · intro hx
      have h1 : x ∈ Lk k {qk k x} := hqk_mem k x
      have h2 : Lk k {qk k x} ≤ Lk k A := (Lk k).monotone (Set.singleton_subset_iff.2 hx)
      exact h2 h1
    · intro hx
      rw [hL] at hx
      obtain ⟨d, hx'⟩ := Opens.mem_iSup.1 hx
      obtain ⟨hdA, hxd⟩ := Opens.mem_iSup.1 hx'
      rw [← (hqk_eq_iff k x d).2 hxd] at hdA
      exact hdA
  have hqk_cont (k : K _⦋0⦌) : Continuous (qk k) := by
    rw [continuous_def]
    intro A _
    rw [hqk_preimage]
    exact (Lk k A).isOpen
  have hMemRk_iff (k : K _⦋0⦌) (W : Opens X) (d : Dk k) :
      d ∈ Rk k W ↔ qk k ⁻¹' {d} ⊆ (W : Set X) := by
    rw [← Set.singleton_subset_iff, ← hGC k, ← SetLike.coe_subset_coe, ← hqk_preimage]
  -- Order separation of `Rk` via `subterminalClass_le_of_legs_le`
  have hSep : ∀ W U : Opens X, (∀ k, Rk k W ⊆ Rk k U) → W ≤ U := by
    intro W U hWU
    let uW := openSubterminal W
    let uU := openSubterminal U
    have huW : IsTruncatedObject (-1) uW := isTruncatedObject_openSubterminal W
    have huU : IsTruncatedObject (-1) uU := isTruncatedObject_openSubterminal U
    have ha : IsTruncatedObject (-1) (e.app (op ⦋0⦌) uW) :=
      (isTruncatedObject_iff_of_categoricalEquivalence he uW).2 huW
    have hb : IsTruncatedObject (-1) (e.app (op ⦋0⦌) uU) :=
      (isTruncatedObject_iff_of_categoricalEquivalence he uU).2 huU
    have hApexEdge : Nonempty (Edge (e.app (op ⦋0⦌) uW) (e.app (op ⦋0⦌) uU)) := by
      refine subterminalClass_le_of_legs_le P ha hb fun k ↦ ?_
      let : (vertexCarrier (D.app (op ⦋0⦌) k).1).Quasicategory :=
        (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k)).quasicategory
      have hkLe : gR k (isoX W) ≤ gR k (isoX U) := (isoK k).le_iff_le.1 (hWU k)
      change ClosedSubtoposPullback.subterminalClassMap _ _ (subterminalClassMk ⟨uW, huW⟩) ≤
        ClosedSubtoposPullback.subterminalClassMap _ _ (subterminalClassMk ⟨uU, huU⟩) at hkLe
      rw [ClosedSubtoposPullback.subterminalClassMap_mk,
        ClosedSubtoposPullback.subterminalClassMap_mk, subterminalClassMk_le_iff] at hkLe
      have hkEdge : Nonempty (Edge ((gk k).pushforward.app (op ⦋0⦌) uW)
          ((gk k).pushforward.app (op ⦋0⦌) uU)) := hkLe
      rw [hgk_push k] at hkEdge
      exact nonempty_hom_of_catEquiv_map (hfk k) hkEdge
    have hShvEdge : Nonempty (Edge uW uU) := nonempty_hom_of_catEquiv_map he hApexEdge
    exact (SpaceSheafSubterminalOpens.openClass_le_iff W U).1
      (by
        dsimp only [SpaceSheafSubterminalOpens.openClass]
        rw [subterminalClassMk_le_iff]
        exact hShvEdge)
  -- Assemble `q : X → ∀ k, Dk k`
  let q : X → ∀ k : K _⦋0⦌, Dk k := fun x k ↦ qk k x
  refine ⟨q, ?_⟩
  have hCont : Continuous q := continuous_pi hqk_cont
  -- Step 1: `IsInducing q`
  have hOpenDecomp (W : Opens X) : W = ⨆ k : K _⦋0⦌, Lk k (Rk k W) := by
    let U : Opens X := ⨆ k : K _⦋0⦌, Lk k (Rk k W)
    have hUW : U ≤ W := iSup_le fun k ↦ (hGC k).l_u_le W
    have hWU : W ≤ U := hSep W U fun k ↦ (hGC k _ _).1 (le_iSup (fun k ↦ Lk k (Rk k W)) k)
    exact le_antisymm hWU hUW
  have hInducing : Topology.IsInducing q := by
    refine ⟨TopologicalSpace.ext_iff.2 fun s ↦ ?_⟩
    rw [isOpen_induced_iff]
    constructor
    · intro hs
      let W : Opens X := ⟨s, hs⟩
      let t : Set (∀ k : K _⦋0⦌, Dk k) := ⋃ k : K _⦋0⦌, { z | z k ∈ Rk k W }
      refine ⟨t, isOpen_iUnion fun k ↦ (isOpen_discrete (Rk k W)).preimage (continuous_apply k), ?_⟩
      ext x
      have hMemT : x ∈ q ⁻¹' t ↔ ∃ k, qk k x ∈ Rk k W := by
        simp only [t, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, q]
      rw [hMemT]
      change (∃ k, qk k x ∈ Rk k W) ↔ x ∈ W
      conv_rhs => rw [hOpenDecomp W]
      constructor
      · rintro ⟨k, hkx⟩
        have hx : x ∈ Lk k (Rk k W) := by rw [← SetLike.mem_coe, ← hqk_preimage]; exact hkx
        exact Opens.mem_iSup.2 ⟨k, hx⟩
      · intro hx
        obtain ⟨k, hxk⟩ := Opens.mem_iSup.1 hx
        refine ⟨k, ?_⟩
        change x ∈ qk k ⁻¹' (Rk k W)
        rw [hqk_preimage]
        exact hxk
    · rintro ⟨t, ht, rfl⟩
      exact ht.preimage hCont
  -- Step 2: `Function.Injective q`
  have hInj : Function.Injective q := by
    intro x y hxy
    by_contra hne
    let W : Opens X := ⟨{y}ᶜ, isOpen_compl_singleton⟩
    have hxW : x ∈ W := hne
    rw [hOpenDecomp W] at hxW
    obtain ⟨k, hxk⟩ := Opens.mem_iSup.1 hxW
    have hkx : qk k x ∈ Rk k W := by
      change x ∈ qk k ⁻¹' (Rk k W)
      rw [hqk_preimage]; exact hxk
    have hky : qk k y ∈ Rk k W := by
      have hkEq : qk k x = qk k y := congrFun hxy k
      rwa [← hkEq]
    have hyW : y ∈ W := ((hMemRk_iff k W (qk k y)).1 hky) rfl
    exact hyW rfl
  -- Step 3: `IsClosed (Set.range q)` via pair-lifting
  have hClosed : IsClosed (Set.range q) := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    by_cases hK : IsEmpty (K _⦋0⦌)
    · have hne : (Set.range q).Nonempty := by
        by_contra hEmpty
        rw [Set.not_nonempty_iff_eq_empty.1 hEmpty, closure_empty] at hz
        exact hz
      obtain ⟨_, x, rfl⟩ := hne
      refine ⟨x, funext fun k ↦ isEmptyElim k⟩
    · rw [not_isEmpty_iff] at hK
      -- Stagewise subterminal targets corresponding to `{z k}ᶜ`
      have hStageLift : ∀ k : K _⦋0⦌,
          let : (vertexCarrier (D.app (op ⦋0⦌) k).1).Quasicategory :=
            (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k)).quasicategory
          ∃ bk : (vertexCarrier (D.app (op ⦋0⦌) k).1) _⦋0⦌,
            IsTruncatedObject (-1) bk ∧
            ∀ (w : (vertexCarrier P.apex.1) _⦋0⦌) (W : Opens X),
              Nonempty (HomotopyCategory.mk (e.app (op ⦋0⦌) (openSubterminal W)) ≅
                HomotopyCategory.mk w) →
              (Rk k W = ({z k}ᶜ : Set (Dk k)) ↔
                Nonempty (HomotopyCategory.mk
                  ((ToposShape.edgePushforward (P.leg k)).app (op ⦋0⦌) w) ≅
                  HomotopyCategory.mk bk)) := by
        intro k
        let : (vertexCarrier (D.app (op ⦋0⦌) k).1).Quasicategory :=
          (isInfinityTopos_of_mem_rTop (D.app (op ⦋0⦌) k)).quasicategory
        obtain ⟨fkInv, hfkInv, _, hfk2⟩ := exists_homotopyInverse_catEquiv (hfk k)
        obtain ⟨β⟩ := hfk2.nonempty_mapHomotopyCategory_iso
        obtain ⟨bkS, hbkS⟩ := Quotient.exists_rep ((isoK k).symm ({z k}ᶜ : Set (Dk k)))
        let bk := fkInv.app (op ⦋0⦌) bkS.1
        have hbkSub : IsTruncatedObject (-1) bk :=
          (isTruncatedObject_iff_of_categoricalEquivalence hfkInv bkS.1).2 bkS.2
        have hfkBk : Nonempty (HomotopyCategory.mk ((fk k).app (op ⦋0⦌) bk) ≅
            HomotopyCategory.mk bkS.1) := ⟨β.app (HomotopyCategory.mk bkS.1)⟩
        refine ⟨bk, hbkSub, fun w W ⟨isoW⟩ ↦ ?_⟩
        have hEqClass : Rk k W = ({z k}ᶜ : Set (Dk k)) ↔
            gR k (isoX W) = subterminalClassMk bkS := by
          have hbkS' : subterminalClassMk bkS = (isoK k).symm ({z k}ᶜ : Set (Dk k)) := hbkS
          rw [hbkS']
          exact ⟨fun h ↦ (isoK k).injective (by simpa [Rk] using h),
            fun h ↦ by simpa [Rk] using congrArg (isoK k) h⟩
        rw [hEqClass]
        change ClosedSubtoposPullback.subterminalClassMap _ _
            (subterminalClassMk ⟨openSubterminal W, isTruncatedObject_openSubterminal W⟩) =
            subterminalClassMk bkS ↔ _
        rw [ClosedSubtoposPullback.subterminalClassMap_mk, subterminalClassMk_eq_iff]
        have hImgIso : HomotopyCategory.mk ((gk k).pushforward.app (op ⦋0⦌) (openSubterminal W)) ≅
            HomotopyCategory.mk ((fk k).app (op ⦋0⦌)
              ((ToposShape.edgePushforward (P.leg k)).app (op ⦋0⦌) w)) := by
          have h1 : (gk k).pushforward.app (op ⦋0⦌) (openSubterminal W) =
              (fk k).app (op ⦋0⦌)
                ((ToposShape.edgePushforward (P.leg k)).app (op ⦋0⦌)
                  (e.app (op ⦋0⦌) (openSubterminal W))) := by
            rw [hgk_push k]; rfl
          exact eqToIso (congrArg HomotopyCategory.mk h1) ≪≫
            (mapHomotopyCategory (fk k)).mapIso
              ((mapHomotopyCategory (ToposShape.edgePushforward (P.leg k))).mapIso isoW)
        obtain ⟨isoBk⟩ := hfkBk
        constructor
        · rintro ⟨isoS⟩
          exact nonempty_iso_of_catEquiv_map (hfk k) ⟨hImgIso.symm ≪≫ isoS ≪≫ isoBk.symm⟩
        · rintro ⟨isoD⟩
          exact ⟨hImgIso ≪≫ (mapHomotopyCategory (fk k)).mapIso isoD ≪≫ isoBk⟩
      choose bk hbkSub hbkChar using hStageLift
      have hpair : ∀ k₀ k₁ : K _⦋0⦌,
          ∃ w : (vertexCarrier P.apex.1) _⦋0⦌,
            Nonempty (HomotopyCategory.mk ((ToposShape.edgePushforward (P.leg k₀)).app (op ⦋0⦌) w) ≅
              HomotopyCategory.mk (bk k₀)) ∧
            Nonempty (HomotopyCategory.mk ((ToposShape.edgePushforward (P.leg k₁)).app (op ⦋0⦌) w) ≅
              HomotopyCategory.mk (bk k₁)) := by
        intro k₀ k₁
        let N : Set (∀ k : K _⦋0⦌, Dk k) := { w | w k₀ = z k₀ } ∩ { w | w k₁ = z k₁ }
        have hNopen : IsOpen N :=
          ((isOpen_discrete {z k₀}).preimage (continuous_apply k₀)).inter
            ((isOpen_discrete {z k₁}).preimage (continuous_apply k₁))
        have hzN : z ∈ N := ⟨rfl, rfl⟩
        obtain ⟨_, ⟨hx0, hx1⟩, x, rfl⟩ := mem_closure_iff.1 hz N hNopen hzN
        let Wx : Opens X := ⟨{x}ᶜ, isOpen_compl_singleton⟩
        have hRkWx (k : K _⦋0⦌) : Rk k Wx = ({qk k x}ᶜ : Set (Dk k)) := by
          ext d
          rw [hMemRk_iff]
          change qk k ⁻¹' {d} ⊆ ({x}ᶜ : Set X) ↔ d ≠ qk k x
          constructor
          · intro hSub hEq
            exact hSub hEq.symm rfl
          · intro hNe y hy hEq
            exact hNe (hy.symm.trans (congrArg (qk k) hEq))
        have hx0' : qk k₀ x = z k₀ := hx0
        have hx1' : qk k₁ x = z k₁ := hx1
        refine ⟨e.app (op ⦋0⦌) (openSubterminal Wx), ?_, ?_⟩
        · exact (hbkChar k₀ _ Wx ⟨Iso.refl _⟩).1 ((hRkWx k₀).trans (by rw [hx0']))
        · exact (hbkChar k₁ _ Wx ⟨Iso.refl _⟩).1 ((hRkWx k₁).trans (by rw [hx1']))
      obtain ⟨xApex, hxSub, hxLegs⟩ := exists_subterminal_lift_of_pair_lifts P bk hbkSub hpair
      obtain ⟨eInv, heInv, _, he2⟩ := exists_homotopyInverse_catEquiv he
      obtain ⟨γ⟩ := he2.nonempty_mapHomotopyCategory_iso
      let F := eInv.app (op ⦋0⦌) xApex
      have hFSub : IsTruncatedObject (-1) F :=
        (isTruncatedObject_iff_of_categoricalEquivalence heInv xApex).2 hxSub
      let W : Opens X := isoX.symm (subterminalClassMk ⟨F, hFSub⟩)
      have hWiso : Nonempty (HomotopyCategory.mk (e.app (op ⦋0⦌) (openSubterminal W)) ≅
          HomotopyCategory.mk xApex) := by
        have hWF : Nonempty (HomotopyCategory.mk (openSubterminal W) ≅ HomotopyCategory.mk F) :=
          (subterminalClassMk_eq_iff ⟨openSubterminal W, isTruncatedObject_openSubterminal W⟩
            ⟨F, hFSub⟩).1 (isoX.apply_symm_apply _)
        obtain ⟨isoWF⟩ := hWF
        exact ⟨(mapHomotopyCategory e).mapIso isoWF ≪≫ γ.app (HomotopyCategory.mk xApex)⟩
      have hRkW : ∀ k : K _⦋0⦌, Rk k W = ({z k}ᶜ : Set (Dk k)) :=
        fun k ↦ (hbkChar k xApex W hWiso).2 (hxLegs k)
      have hWneTop : W ≠ ⊤ := by
        intro hEq
        obtain ⟨k₀⟩ := hK
        have hUniv : Rk k₀ W = Set.univ := by
          rw [hEq]
          exact Set.eq_univ_of_subset ((hGC k₀ Set.univ ⊤).1 (by rw [hTop k₀])) rfl
        have hMem : z k₀ ∈ Rk k₀ W := by rw [hUniv]; trivial
        rw [hRkW k₀] at hMem
        exact hMem rfl
      have hExistsNotMem : ∃ x : X, x ∉ W := by
        by_contra hAll
        push Not at hAll
        exact hWneTop (SetLike.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ hAll x⟩)
      obtain ⟨x, hxNotW⟩ := hExistsNotMem
      refine ⟨x, funext fun k ↦ ?_⟩
      by_contra hNe
      have hMem : qk k x ∈ Rk k W := by rw [hRkW k]; exact hNe
      exact hxNotW (((hMemRk_iff k W (qk k x)).1 hMem) rfl)
  exact ⟨⟨hInducing, hInj⟩, hClosed⟩

/-- Symmetric form of `exists_closedEmbedding_of_categoricalEquivalence_sliceLimitCone` for a
categorical equivalence oriented from the limit apex to `Shv(X)`. -/
theorem exists_closedEmbedding_of_categoricalEquivalence_sliceLimitCone_symm
    (X : Type (u + 1)) [TopologicalSpace X] [T1Space X] [Small.{u} X]
    {K : SSet.{u + 2}} {D : K ⟶ (rTop.{u} : SSet.{u + 2})}
    (P : CofilteredRTopLimitCone D)
    (S : K _⦋0⦌ → spaces.{u} _⦋0⦌)
    (hStage : ∀ k : K _⦋0⦌,
      ∃ f : vertexCarrier (D.app (op ⦋0⦌) k).1 ⟶
          simplicialOvercategory (SSet.const (S k) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}),
        SSet.categoricalEquivalences f)
    (e : vertexCarrier P.apex.1 ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))
    (he : SSet.categoricalEquivalences e) :
    ∃ q : X → ∀ k : K _⦋0⦌, π₀ (spaces.vertexEquiv (S k)).obj,
      @Topology.IsClosedEmbedding _ _ _ (Pi.topologicalSpace (t₂ := fun _ ↦ ⊥)) q := by
  let : (vertexCarrier P.apex.1).Quasicategory := (isInfinityTopos_of_mem_rTop P.apex).quasicategory
  obtain ⟨eInv, heInv, -, -⟩ := exists_homotopyInverse_catEquiv he
  exact exists_closedEmbedding_of_categoricalEquivalence_sliceLimitCone X P S hStage eInv heInv

private theorem printedLocalSystemsDiagram_at_vertex
    (F : spaces.{u} ⟶ spaces.{u})
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (k : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (pullback pointedSpacesProjection F)) _⦋0⦌) :
    (printedLocalSystemsDiagram F ψ).app (op ⦋0⦌) k =
      lTopVertexToRTop (ψ.app (op ⦋0⦌)
        (opObjEquiv.symm (ULift.up ((proSpaceClassifierProjection F).app (op ⦋0⦌) k.down)))) := by
  unfold printedLocalSystemsDiagram SuppliedRepresentableSliceFunctor.ofLTop dualizeLTopDiagram
  change opObjEquiv ((ψ ≫ lTopToRTopOp).app (op ⦋0⦌)
    (opObjEquiv.symm (ULift.up ((proSpaceClassifierProjection F).app (op ⦋0⦌) k.down)))) = _
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, lTopToRTopOp_vertex, Equiv.apply_symm_apply]

/-- **Non-Pro-space obstruction for `Shv([0, ω₁))`.**
For every functor `F : 𝒮 ⟶ 𝒮`, every slice classifier `ψ` of the Cartesian fibration
`EtaleSliceFibration.targetEval spaces.{u}`, and every preserved `RTop` limit cone `P` over
`printedLocalSystemsDiagram F ψ`, the sheaf ∞-topos `Shv([0, ω₁))` is not categorically
equivalent (in either direction) to the limit apex `P.apex`. -/
theorem not_categoricalEquivalence_ordinalSpace_printedLocalSystems
    (F : spaces.{u} ⟶ spaces.{u})
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (hψ : ClassifiesCartesianFibration (EtaleSliceFibration.targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι)))
    (P : CofilteredRTopLimitCone (printedLocalSystemsDiagram F ψ)) :
    (¬ ∃ e : (sheavesOfSpace OrdinalSpace.{u} spaces.{u} : SSet.{u + 1}) ⟶ vertexCarrier P.apex.1,
      SSet.categoricalEquivalences e) ∧
    (¬ ∃ e : vertexCarrier P.apex.1 ⟶ (sheavesOfSpace OrdinalSpace.{u} spaces.{u} : SSet.{u + 1}),
      SSet.categoricalEquivalences e) := by
  let S : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (pullback pointedSpacesProjection F)) _⦋0⦌ →
      spaces.{u} _⦋0⦌ :=
    fun k ↦ (proSpaceClassifierProjection F).app (op ⦋0⦌) k.down
  have hStage : ∀ k,
      ∃ f : vertexCarrier ((printedLocalSystemsDiagram F ψ).app (op ⦋0⦌) k).1 ⟶
          simplicialOvercategory (SSet.const (S k) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}),
        SSet.categoricalEquivalences f := by
    intro k
    rw [printedLocalSystemsDiagram_at_vertex F ψ k]
    exact exists_categoricalEquivalence_spacesSliceClassifierVertex ψ hψ (S k)
  let : ∀ k, TopologicalSpace (π₀ (spaces.vertexEquiv (S k)).obj) := fun _ ↦ ⊥
  have : ∀ k, DiscreteTopology (π₀ (spaces.vertexEquiv (S k)).obj) := fun _ ↦ ⟨rfl⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨e, he⟩
    obtain ⟨q, hq⟩ :=
      exists_closedEmbedding_of_categoricalEquivalence_sliceLimitCone
        OrdinalSpace.{u} P S hStage e he
    exact not_isClosedEmbedding_Iio_omega_one_discrete_product q hq
  · rintro ⟨e, he⟩
    obtain ⟨q, hq⟩ :=
      exists_closedEmbedding_of_categoricalEquivalence_sliceLimitCone_symm
        OrdinalSpace.{u} P S hStage e he
    exact not_isClosedEmbedding_Iio_omega_one_discrete_product q hq

/-- **HTT Remark 7.1.6.13** (Lurie, *Higher Topos Theory*, April 9, 2017, printed p. 716,
PDF p. 734).

1. **Forward direction**: for every Pro-space `F : 𝒮 ⟶ 𝒮`, there exist a slice classifier `ψ` of
   `EtaleSliceFibration.targetEval spaces.{u}` and a preserved `RTop` limit cone `P` of
   `printedLocalSystemsDiagram F ψ` whose canonical projection
   `overSpacesMorphism P.apex : 𝒮_{/X̂} ⟶ 𝒮` is algebraic.
2. **Converse failure**: the global-sections geometric morphism (and indeed every geometric
   morphism) `Shv([0, ω₁)) ⟶ 𝒮` is algebraic, yet `Shv([0, ω₁))` is not categorically equivalent
   (in either direction) to the apex of any preserved `RTop` limit cone of
   `printedLocalSystemsDiagram F ψ`, for any `F : 𝒮 ⟶ 𝒮` and any classifier `ψ`. -/
theorem htt_7_1_6_13 :
    (∀ {F : spaces.{u} ⟶ spaces.{u}}, IsProSpace F →
      ∃ (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
        (_ : ClassifiesCartesianFibration (EtaleSliceFibration.targetEval spaces.{u})
          (oppositeOfClassifier (ψ ≫ LTop.{u}.ι)))
        (P : CofilteredRTopLimitCone (printedLocalSystemsDiagram F ψ)),
        (overSpacesMorphism P.apex).IsAlgebraic) ∧
    (sheafGlobalSectionsGeometricMorphism OrdinalSpace.{u}).IsAlgebraic ∧
    (∀ p : GeometricMorphism.{u, u + 1}
      (sheavesOfSpace OrdinalSpace.{u} spaces.{u} : SSet.{u + 1}) spaces.{u}, p.IsAlgebraic) ∧
    (∀ (F : spaces.{u} ⟶ spaces.{u})
      (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
      (_ : ClassifiesCartesianFibration (EtaleSliceFibration.targetEval spaces.{u})
        (oppositeOfClassifier (ψ ≫ LTop.{u}.ι)))
      (P : CofilteredRTopLimitCone (printedLocalSystemsDiagram F ψ)),
      (¬ ∃ e : (sheavesOfSpace OrdinalSpace.{u} spaces.{u} : SSet.{u + 1}) ⟶ vertexCarrier P.apex.1,
        SSet.categoricalEquivalences e) ∧
      (¬ ∃ e : vertexCarrier P.apex.1 ⟶ (sheavesOfSpace OrdinalSpace.{u} spaces.{u} : SSet.{u + 1}),
        SSet.categoricalEquivalences e)) :=
  ⟨fun hF ↦ exists_isAlgebraic_printedLocalSystemsProjection hF,
    isAlgebraic_sheafGlobalSections_ordinalSpace.{u},
    isAlgebraic_of_ordinalSpace.{u},
    fun F ψ hψ P ↦ not_categoricalEquivalence_ordinalSpace_printedLocalSystems F ψ hψ P⟩

end ClosedEmbeddingExtraction

end

end HigherToposTheory
