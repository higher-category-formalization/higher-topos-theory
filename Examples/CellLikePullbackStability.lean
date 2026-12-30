module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter7.CellLikeProperMorphisms
import HigherToposTheory.Chapter7.CellLikePullbackStability
import HigherToposTheory.Chapter7.CoveringDimensionSpheres
import HigherToposTheory.Chapter7.LocalCoveringDimension
import HigherToposTheory.Chapter7.OrdinaryNerveFilteredColimits
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Examples for Base-Change Stability of Cell-Like Geometric Morphisms (HTT Remark 7.3.6.8)

This module exhibits concrete witnesses and negative controls for
`HigherToposTheory.CellLikePullbackStability.isToposCellLike_of_isPullbackSquare`
(HTT Remark 7.3.6.8):

1. **Non-trivial base change of a non-identity cell-like morphism.** Taking the cell-like
   geometric morphism `p : Sh(ℚ) ⟶ Sh(ℚ)` induced by the reflection `x ↦ -x` on `ℚ` and the
   finitely complete small quasicategory `C = nerve Bool` with final object `true`, the
   functor-topos pullback square `functorToposPullbackSquare isFinal_nerveBool_true p` in `rTop.{0}`
   pulls `p` back along `evalAtInitialGeometricMorphism : Fun(U((nerve Bool)ᵒᵖ), Sh(ℚ)) ⟶ Sh(ℚ)`
   to the cell-like geometric morphism `Fun(U((nerve Bool)ᵒᵖ), p)`.
2. **Non-equivalence of the base-change morphism.** On `spaces.{0}`, the base-change morphism
   `evalAtInitialGeometricMorphism : Fun(U((nerve Bool)ᵒᵖ), spaces.{0}) ⟶ spaces.{0}` is genuinely
   not a categorical equivalence: the diagrams `∅ ⟶ 1` and `∅ ⟶ ∅` have the same initial-vertex
   value `∅`, yet are non-isomorphic in `Fun(U((nerve Bool)ᵒᵖ), spaces.{0})`.
3. **Negative controls.** Neither the cell-like hypothesis nor the properness hypothesis can be
   dropped: `ℚ × Bool ⟶ ℚ` is not cell-like (its fibres are disconnected), and
   `discreteToUnitInterval : I' ⟶ I` has fiberwise trivial shape yet fails to be proper (hence
   fails to be cell-like).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.CellLikeProperMorphisms
open HigherToposTheory.CellLikePullback HigherToposTheory.CellLikePullbackStability
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open TopologicalSpace unitInterval
open scoped Simplicial

namespace Examples.CellLikePullbackStability

noncomputable section

/-- `true` is final in `nerve Bool`. -/
theorem isFinal_nerveBool_true :
    IsFinal (nerve Bool) (nerveEquiv.symm true) :=
  (isFinal_nerve_iff_nonempty_isTerminal true).2 ⟨Limits.isTerminalTop⟩

private abbrev KBool : SSet.{1} :=
  (SSet.uliftFunctor.{1, 0}).obj (nerve Bool).op

private instance : FunctorToTypes.Small.{0} KBool :=
  fun _ ↦ small_of_injective ULift.down_injective

private instance : KBool.Quasicategory :=
  (quasicategory_ulift_iff (nerve Bool).op).2 HigherToposTheory.quasicategory_op

/-- The reflection `x ↦ -x` on `ℚ` induces a cell-like geometric morphism `Sh(ℚ) ⟶ Sh(ℚ)`. -/
private theorem isToposCellLike_neg_rat :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{0, 1} (Homeomorph.neg ℚ : C(ℚ, ℚ)))) := by
  let e := Homeomorph.neg ℚ
  let f := uliftContinuousMap.{0, 1} (e : C(ℚ, ℚ))
  let g := uliftContinuousMap.{0, 1} (e.symm : C(ℚ, ℚ))
  have h₁ : sheafDirectImage f spaces.{0} ≫ sheafDirectImage g spaces.{0} = 𝟙 _ := by
    rw [← sheafDirectImage_comp, ← sheafDirectImage_id]
    exact congrArg (fun k ↦ sheafDirectImage k spaces.{0})
      (ContinuousMap.ext fun x ↦ congrArg ULift.up (e.symm_apply_apply x.down))
  have h₂ : sheafDirectImage g spaces.{0} ≫ sheafDirectImage f spaces.{0} = 𝟙 _ := by
    rw [← sheafDirectImage_comp, ← sheafDirectImage_id]
    exact congrArg (fun k ↦ sheafDirectImage k spaces.{0})
      (ContinuousMap.ext fun x ↦ congrArg ULift.up (e.apply_symm_apply x.down))
  have : IsIso (sheafGeometricMorphism f).pushforward := ⟨_, h₁, h₂⟩
  have hprop : IsProperGeometricMorphism (sheafGeometricMorphism f) :=
    isProperGeometricMorphism_of_equivalence _ (categoricalEquivalences.of_isIso _)
  refine (isToposCellLike_iff_hasFiberwiseTrivialShape
    (hasCoveringDimLE_zero_of_zeroDimensionalSpace ℚ) hprop).2 fun y ↦ ?_
  have : Subsingleton (((e : C(ℚ, ℚ)) ⁻¹' {y}) : Set ℚ) :=
    ⟨fun a b ↦ Subtype.ext (e.injective (a.2.trans b.2.symm))⟩
  have : Nonempty (((e : C(ℚ, ℚ)) ⁻¹' {y}) : Set ℚ) := ⟨⟨e.symm y, e.apply_symm_apply y⟩⟩
  exact hasTrivialSheafShape_of_subsingleton

/-- Pulling back the reflection `x ↦ -x` on `ℚ` along `Fun(U((nerve Bool)ᵒᵖ), Sh(ℚ)) ⟶ Sh(ℚ)`
via `functorToposPullbackSquare` yields a genuine pullback square in `rTop.{0}` whose left vertical
edge is cell-like. -/
theorem isToposCellLike_functorTopos_neg_rat :
    let p := sheafGeometricMorphism
      (uliftContinuousMap.{0, 1} (Homeomorph.neg ℚ : C(ℚ, ℚ)))
    IsPullbackSquare (functorToposPullbackSquare isFinal_nerveBool_true p) ∧
      IsToposCellLike IsProperGeometricMorphism (functorToposGeometricMorphism p KBool) := by
  let p := sheafGeometricMorphism
    (uliftContinuousMap.{0, 1} (Homeomorph.neg ℚ : C(ℚ, ℚ)))
  have hC : AdmitsFiniteColimits (nerve Bool).op :=
    FunctorFilteredColimits.admitsFiniteColimits_op_nerve
  have hsq : IsPullbackSquare (functorToposPullbackSquare isFinal_nerveBool_true p) :=
    isPullbackSquare_functorToposPullbackSquare hC isFinal_nerveBool_true p
  have hEdges := functorToposPullbackSquare_edges isFinal_nerveBool_true p
  exact ⟨hsq, isToposCellLike_of_isPullbackSquare _ hsq hEdges.2.2.1 hEdges.2.2.2
    isToposCellLike_neg_rat⟩

/-- The order-reversing simplicial map `U((nerve Bool)ᵒᵖ) ⟶ Δ[1]` sending `true` to `0` and
`false` to `1`. -/
private def revBoolOp : KBool ⟶ (Δ[1] : SSet.{1}) where
  app n := TypeCat.ofHom fun x ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ if x.down.obj (Fin.rev i) then (0 : Fin 2) else 1, by
        intro i j hij
        have hle : x.down.obj (Fin.rev j) ≤ x.down.obj (Fin.rev i) :=
          CategoryTheory.leOfHom (x.down.map (homOfLE (Fin.rev_le_rev.2 hij)))
        cases h1 : x.down.obj (Fin.rev i) <;> cases h2 : x.down.obj (Fin.rev j) <;>
          simp_all; exact absurd hle (by decide)⟩)
  naturality _ _ f := by
    ext x
    apply SSet.stdSimplex.ext
    intro i
    have hrev : ∀ (k : Fin _),
        ((SimplexCategory.rev.map f.unop).toOrderHom k.rev) = (f.unop.toOrderHom k).rev :=
      fun k ↦ by
        change (f.unop.toOrderHom k.rev.rev).rev = (f.unop.toOrderHom k).rev
        rw [Fin.rev_rev]
    change (if x.down.obj ((SimplexCategory.rev.map f.unop).toOrderHom (Fin.rev i))
        then (0 : Fin 2) else 1) =
      (if x.down.obj (Fin.rev (f.unop.toOrderHom i)) then (0 : Fin 2) else 1)
    rw [hrev]

private theorem revBoolOp_true :
    revBoolOp.app (op ⦋0⦌) (ULift.up (opObjEquiv.symm (nerveEquiv.symm true))) =
      SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
  apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl

private theorem revBoolOp_false :
    revBoolOp.app (op ⦋0⦌) (ULift.up (opObjEquiv.symm (nerveEquiv.symm false))) =
      SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
  apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl

private theorem evalAtVertex_vertexEquiv_symm {K Y : SSet.{1}} (k : K _⦋0⦌) (F : K ⟶ Y) :
    (evalAtVertex k Y).app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv K Y).symm F) =
      F.app (op ⦋0⦌) k := by
  have h : (SSet.const ((functorSimplicialSetVertexEquiv K Y).symm F) :
        (Δ[0] : SSet.{1}) ⟶ (ihom K).obj Y) ≫ evalAtVertex k Y =
      (SSet.const k : (Δ[0] : SSet.{1}) ⟶ K) ≫ F := by
    rw [comp_evalAtVertex]
    have hun : uncurry (SSet.const ((functorSimplicialSetVertexEquiv K Y).symm F) :
          (Δ[0] : SSet.{1}) ⟶ (ihom K).obj Y) =
        fst K (Δ[0] : SSet.{1}) ≫ F := by
      have h1 := Equiv.apply_symm_apply (functorSimplicialSetVertexEquiv K Y) F
      rw [← h1]
      rfl
    rw [hun, ← Category.assoc]
    congr 1
  have h' := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h'
  exact h'

/-- The base-change morphism `evalAtInitialGeometricMorphism : Fun(U((nerve Bool)ᵒᵖ), spaces.{0}) ⟶ spaces.{0}`
is genuinely not a categorical equivalence: the diagrams `∅ ⟶ 1` and `∅ ⟶ ∅` have the same image
`∅` under evaluation at the initial vertex `k₀`, yet are non-isomorphic in `Fun(U((nerve Bool)ᵒᵖ), spaces.{0})`. -/
theorem not_categoricalEquivalences_evalAtInitial_nerveBool :
    ¬ categoricalEquivalences
      (evalAtInitialGeometricMorphism (isInfinityTopos_spaces : IsInfinityTopos.{0, 1} spaces.{0})
        (isInitial_ulift_op_of_isFinal' isFinal_nerveBool_true)).pushforward := by
  intro heq
  let k₀ : KBool _⦋0⦌ := ULift.up (opObjEquiv.symm (nerveEquiv.symm true))
  let k₁ : KBool _⦋0⦌ := ULift.up (opObjEquiv.symm (nerveEquiv.symm false))
  let X₀ : KanCat.{0} := discreteKanFunctor.obj PEmpty
  let X₁ : KanCat.{0} := discreteKanFunctor.obj PUnit
  let emptyToUnit : (PEmpty.{1} : Type 0) ⟶ (PUnit.{1} : Type 0) := TypeCat.ofHom PEmpty.elim
  let e : Edge (spaces.ofKan X₀) (spaces.ofKan X₁) :=
    spacesEdgeOfHom (discreteKanFunctor.map emptyToUnit)
  let F : KBool ⟶ spaces.{0} := revBoolOp ≫ SSet.yonedaEquiv.symm e.edge
  let G : KBool ⟶ spaces.{0} := SSet.const (spaces.ofKan X₀)
  let vF : ((ihom KBool).obj spaces.{0}) _⦋0⦌ :=
    (functorSimplicialSetVertexEquiv KBool spaces.{0}).symm F
  let vG : ((ihom KBool).obj spaces.{0}) _⦋0⦌ :=
    (functorSimplicialSetVertexEquiv KBool spaces.{0}).symm G
  let : ((ihom KBool).obj spaces.{0}).Quasicategory :=
    functorSimplicialSet_quasicategory KBool spaces.{0}
  have hpi : (evalAtInitialGeometricMorphism (isInfinityTopos_spaces : IsInfinityTopos.{0, 1} spaces.{0})
      (isInitial_ulift_op_of_isFinal' isFinal_nerveBool_true)).pushforward =
      evalAtVertex k₀ spaces.{0} := rfl
  rw [hpi] at heq
  let : (mapHomotopyCategory (evalAtVertex k₀ spaces.{0})).IsEquivalence :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      heq).isEquivalence_mapHomotopyCategory
  have hFk0 : (evalAtVertex k₀ spaces.{0}).app (op ⦋0⦌) vF = spaces.ofKan X₀ := by
    rw [evalAtVertex_vertexEquiv_symm]
    change (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (revBoolOp.app (op ⦋0⦌) k₀) = _
    rw [revBoolOp_true]
    have h0 : (Δ[1] : SSet.{1}).map (SimplexCategory.δ (1 : Fin 2)).op
        (SSet.stdSimplex.objMk OrderHom.id) = SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
      apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
    rw [← h0]
    have hnat := ConcreteCategory.congr_hom
      ((SSet.yonedaEquiv.symm e.edge).naturality (SimplexCategory.δ (1 : Fin 2)).op)
      (SSet.stdSimplex.objMk OrderHom.id)
    refine hnat.trans ?_
    change spaces.{0}.δ 1 (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge)) = _
    rw [Equiv.apply_symm_apply]
    exact e.src_eq
  have hGk0 : (evalAtVertex k₀ spaces.{0}).app (op ⦋0⦌) vG = spaces.ofKan X₀ := by
    rw [evalAtVertex_vertexEquiv_symm]; rfl
  have hFk1 : (evalAtVertex k₁ spaces.{0}).app (op ⦋0⦌) vF = spaces.ofKan X₁ := by
    rw [evalAtVertex_vertexEquiv_symm]
    change (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (revBoolOp.app (op ⦋0⦌) k₁) = _
    rw [revBoolOp_false]
    have h1 : (Δ[1] : SSet.{1}).map (SimplexCategory.δ (0 : Fin 2)).op
        (SSet.stdSimplex.objMk OrderHom.id) = SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
      apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
    rw [← h1]
    have hnat := ConcreteCategory.congr_hom
      ((SSet.yonedaEquiv.symm e.edge).naturality (SimplexCategory.δ (0 : Fin 2)).op)
      (SSet.stdSimplex.objMk OrderHom.id)
    refine hnat.trans ?_
    change spaces.{0}.δ 0 (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge)) = _
    rw [Equiv.apply_symm_apply]
    exact e.tgt_eq
  have hGk1 : (evalAtVertex k₁ spaces.{0}).app (op ⦋0⦌) vG = spaces.ofKan X₀ := by
    rw [evalAtVertex_vertexEquiv_symm]; rfl
  let oF : ((ihom KBool).obj spaces.{0}).HomotopyCategory := ⟨⟨vF⟩⟩
  let oG : ((ihom KBool).obj spaces.{0}).HomotopyCategory := ⟨⟨vG⟩⟩
  have hObjEq : (mapHomotopyCategory (evalAtVertex k₀ spaces.{0})).obj oF =
      (mapHomotopyCategory (evalAtVertex k₀ spaces.{0})).obj oG := by
    change (⟨⟨(evalAtVertex k₀ spaces.{0}).app (op ⦋0⦌) vF⟩⟩ : spaces.{0}.HomotopyCategory) =
      ⟨⟨(evalAtVertex k₀ spaces.{0}).app (op ⦋0⦌) vG⟩⟩
    rw [hFk0, hGk0]
  let isoBase : (mapHomotopyCategory (evalAtVertex k₀ spaces.{0})).obj oF ≅
      (mapHomotopyCategory (evalAtVertex k₀ spaces.{0})).obj oG := eqToIso hObjEq
  let fHom : oF ⟶ oG :=
    (mapHomotopyCategory (evalAtVertex k₀ spaces.{0})).preimage isoBase.hom
  have hObjFk1 : (mapHomotopyCategory (evalAtVertex k₁ spaces.{0})).obj oF =
      (⟨⟨spaces.ofKan X₁⟩⟩ : spaces.{0}.HomotopyCategory) := by
    change (⟨⟨(evalAtVertex k₁ spaces.{0}).app (op ⦋0⦌) vF⟩⟩ : spaces.{0}.HomotopyCategory) = _
    rw [hFk1]
  have hObjGk1 : (mapHomotopyCategory (evalAtVertex k₁ spaces.{0})).obj oG =
      (⟨⟨spaces.ofKan X₀⟩⟩ : spaces.{0}.HomotopyCategory) := by
    change (⟨⟨(evalAtVertex k₁ spaces.{0}).app (op ⦋0⦌) vG⟩⟩ : spaces.{0}.HomotopyCategory) = _
    rw [hGk1]
  let gHom : (⟨⟨spaces.ofKan X₁⟩⟩ : spaces.{0}.HomotopyCategory) ⟶ ⟨⟨spaces.ofKan X₀⟩⟩ :=
    eqToHom hObjFk1.symm ≫
      (mapHomotopyCategory (evalAtVertex k₁ spaces.{0})).map fHom ≫
      eqToHom hObjGk1
  obtain ⟨e', -⟩ := exists_edge_of_homotopyCategory_hom gHom
  let hMap : X₁ ⟶ X₀ := eqToHom (spaces.vertexEquiv.apply_symm_apply X₁).symm ≫
    spacesHom e' ≫ eqToHom (spaces.vertexEquiv.apply_symm_apply X₀)
  exact PEmpty.elim (hMap.hom.app (op ⦋0⦌) PUnit.unit)

/-- Negative control: `ℚ × Bool ⟶ ℚ` is not cell-like (its fibre over `0` is disconnected),
showing the cell-like hypothesis on `p` in HTT Remark 7.3.6.8 cannot be dropped. -/
theorem negativeControl_nonCellLike_fst :
    ¬ IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{0, 1} (.fst : C(ℚ × Bool, ℚ)))) := by
  intro h
  let F := ((.fst : C(ℚ × Bool, ℚ)) ⁻¹' {0} : Set (ℚ × Bool))
  have : ConnectedSpace (ULift.{1} F) :=
    connectedSpace_of_hasTrivialSheafShape (hasFiberwiseTrivialShape_of_isToposCellLike h 0)
  have hf : Continuous fun x : ULift.{1} F ↦ x.down.1.2 := by fun_prop
  exact Bool.false_ne_true (hf.isConst_of_preconnectedSpace ⟨⟨(0, false), rfl⟩⟩
    ⟨⟨(0, true), rfl⟩⟩)

/-- Negative control: `discreteToUnitInterval : I' ⟶ I` has fiberwise trivial shape yet is not
proper (hence not cell-like), showing properness cannot be dropped in HTT Remark 7.3.6.8. -/
theorem negativeControl_nonProper_discreteToUnitInterval :
    HasFiberwiseTrivialShape discreteToUnitInterval ∧
      ¬ IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{0, 1} discreteToUnitInterval)) :=
  ⟨hasFiberwiseTrivialShape_discreteToUnitInterval, fun h ↦
    not_hasFullyFaithfulInverseImage_discreteToUnitInterval
      ((isToposCellLike_iff_hasFiberwiseTrivialShape hasCoveringDimLE_one_unitInterval h.1).2
        hasFiberwiseTrivialShape_discreteToUnitInterval).2⟩

end

end Examples.CellLikePullbackStability
