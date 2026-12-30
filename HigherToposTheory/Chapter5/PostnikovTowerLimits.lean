module

public import HigherToposTheory.Chapter7.PostnikovTowerExtension
import all HigherToposTheory.Chapter7.PostnikovTowerExtension
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.TwoTipConeChart
import all LeanFormalizations.Quasicategories.OvercategoryOpposite
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter3.CartesianMappingSimplexApproximation
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.DiagramsIntoTruncated
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Postnikov towers as limit diagrams

This module proves the argument of
[HTT Remark 5.5.6.25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=517)
(April 9, 2017, printed p. 499): if Postnikov towers in `X` converge, then every Postnikov tower
in `X` is a limit diagram. A tower `F : N(ℤ_{≥ 0}^∞)^op ⟶ X` is read as a cone
`Δ⁰ ⋆ N(ℤ_{≥ 0})^op ⟶ X` with cone point `F(∞)` through the chart `towerConeChart`.

The printed argument computes `Map(Y, X(∞))` as `lim Map(τ≤n Y, X(n)) ≃ lim Map(Y, X(n))`. Here
the first step uses the hypothesis that restricting Postnikov towers along
`N(ℤ_{≥ 0})^op ⊆ N(ℤ_{≥ 0}^∞)^op` is fully faithful. Convergence in the sense of
HTT Definition 5.5.6.23 is the stronger statement that this restriction is an equivalence onto
the Postnikov pretowers. The second step is pointwise. Lift the tower to a family of Postnikov
towers by HTT Lemma 7.2.1.11. Its stage `m` is then a tower that is constant up to equivalence
from stage `m` on, and such towers are limit diagrams.

## Main results

Let `X` be a quasicategory whose truncation subcategories `τ≤n X ⊆ X` (`n : ℕ`) are reflective.
This is the hypothesis under which the Book proves HTT Lemma 7.2.1.11. It holds when `X` is
presentable, by HTT Proposition 5.5.6.18.

* `isLimitDiagram_of_forall_isEquivalenceEdge`: a cone over a weakly contractible simplicial set
  that carries every edge to an equivalence is a limit diagram.
* `isLimitDiagram_towerConeChart_of_isEquivalenceEdge`: a tower whose transition edges are
  equivalences from some stage `k` on is a limit diagram.
* `isLimitDiagram_towerConeChart_of_isPostnikovTower`: if restriction of Postnikov towers to
  `N(ℤ_{≥ 0})^op` is fully faithful, every Postnikov tower is a limit diagram.
* `isLimitDiagram_towerConeChart_of_isPostnikovTower_of_isTruncatedObject`: if every object of
  `X` is `k`-truncated, every Postnikov tower in `X` is a limit diagram. This case needs neither
  hypothesis above.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet CartesianMonoidalCategory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

/-! ### Limits whose edges are equivalences -/

private theorem isEquivalenceEdge_comp_op {Y C : SSet.{u}} [C.Quasicategory] (g : Y ⟶ C)
    (hg : ∀ ε : (Δ[1] : SSet.{u}) ⟶ Y, IsEquivalenceEdge (ε ≫ g))
    (η : (Δ[1] : SSet.{u}) ⟶ Y.op) : IsEquivalenceEdge (η ≫ opFunctor.map g) := by
  rw [← opEdgeMap_unopEdge η]
  have h : LeanFormalizations.Quasicategories.opEdgeMap (MarkedSSet.unopEdge η) ≫
      opFunctor.map g = edgeOp (MarkedSSet.unopEdge η ≫ g) := by
    simp only [LeanFormalizations.Quasicategories.opEdgeMap, edgeOp, Functor.map_comp,
      Category.assoc]
  rw [h]
  exact isEquivalenceEdge_op_iff.2 (hg _)

set_option backward.isDefEq.respectTransparency false in
/-- A cone over a weakly contractible simplicial set all of whose edges are equivalences is a
limit cone. -/
theorem isLimitDiagram_of_forall_isEquivalenceEdge {K C : SSet.{u}} [C.Quasicategory]
    (hK : IsWeaklyContractible K) (q : simplicialLeftCone K ⟶ C)
    (hq : ∀ ε : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone K, IsEquivalenceEdge (ε ≫ q)) :
    IsLimitDiagram q := by
  let : C.op.Quasicategory := quasicategory_op
  rw [isLimitDiagram_iff_isColimitDiagram_opposite]
  have hK' : IsWeaklyContractible K.op := (isWeaklyContractible_op_iff K).2 hK
  have hall (ε : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K.op) :
      IsEquivalenceEdge (ε ≫ oppositeLimitConeDiagram q) := by
    unfold oppositeLimitConeDiagram
    rw [← Category.assoc]
    exact isEquivalenceEdge_comp_op q hq _
  have hiso (ε : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K.op) :
      IsIso (SSet.HomotopyCategory.homMk
        (SSet.Edge.mk' ((oppositeLimitConeDiagram q).app (op ⦋1⦌) (SSet.yonedaEquiv ε)))) := by
    have h := hall ε
    unfold IsEquivalenceEdge at h
    rwa [SSet.yonedaEquiv_comp] at h
  refine (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible_of_inl hK'
    (oppositeLimitConeDiagram q) (fun e ↦ ?_)).2 (fun e ↦ ?_)
  · have h := hiso (SSet.yonedaEquiv.symm e ≫ simplicialRightConeDiagram.app K.op)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact h
  · have h := hiso (SSet.yonedaEquiv.symm e)
    rw [Equiv.apply_symm_apply] at h
    exact h

/-! ### Uniqueness of localizations in the homotopy category -/

/-- Two morphisms out of `c` with the universal property for a class of targets containing both
codomains differ by an isomorphism. -/
private theorem isIso_of_comp_eq_of_bijective {𝒞 : Type*} [Category 𝒞] (P : 𝒞 → Prop)
    {c d d' : 𝒞} {φ : c ⟶ d} {φ' : c ⟶ d'} (hd : P d) (hd' : P d')
    (hφ : ∀ z, P z → Function.Bijective (fun s : d ⟶ z ↦ φ ≫ s))
    (hφ' : ∀ z, P z → Function.Bijective (fun s : d' ⟶ z ↦ φ' ≫ s))
    {g : d ⟶ d'} (hg : φ ≫ g = φ') : IsIso g := by
  obtain ⟨h, hh⟩ := (hφ' d hd).2 φ
  dsimp only at hh
  refine ⟨h, ?_, ?_⟩
  · apply (hφ d hd).1
    dsimp only
    rw [← Category.assoc, hg, hh, Category.comp_id]
  · apply (hφ' d' hd').1
    dsimp only
    rw [← Category.assoc, hh, hg, Category.comp_id]

/-! ### The cone chart of `N(ℤ_{≥ 0}^∞)^op` -/

/-- The identification `Δ⁰ ⋆ N(ℤ_{≥ 0})^op ≅ N(ℤ_{≥ 0}^∞)^op`, sending the cone point to `∞`. -/
abbrev towerConeChart : simplicialLeftCone (nerve (ULift.{u} ℕ)).op ⟶ postnikovIndex.{u} :=
  (EndpointChain.topFlagLeftConeChart (ULift.{u} ℕ)).hom

set_option backward.isDefEq.respectTransparency false in
private theorem towerConeChart_apex :
    simplicialLeftConePoint.app (nerve (ULift.{u} ℕ)).op ≫ towerConeChart.{u} =
      SSet.const (SSet.opObjEquiv.symm (ComposableArrows.mk₀ (⊤ : postnikovPoset.{u}))) := by
  let P := ULift.{u} ℕ
  have h : simplicialLeftConePoint.app (nerve P).op ≫
      (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso (nerve P) ⦋0⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (simplicialRightConePoint.app (nerve P)) := by
    rw [Iso.comp_inv_eq, Category.assoc]
    change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] (nerve P).op =
      (stdSimplex.opIso ⦋0⦌).inv ≫
        SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr (nerve P)
          ((SSet.stdSimplex.{u}).obj ⦋0⦌)) ≫
          (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso (nerve P) ⦋0⦌).hom
    exact ((congrArg ((stdSimplex.opIso ⦋0⦌).inv ≫ ·)
      (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_free (nerve P) ⦋0⦌)).trans
        (Iso.inv_hom_id_assoc _ _)).symm
  simp only [towerConeChart, EndpointChain.topFlagLeftConeChart, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp,
    EndpointChain.topFlagRightConeChart_apex]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rfl

private theorem simplicialLeftCone_vertex_cases {K : SSet.{u}}
    (z : (simplicialLeftCone K) _⦋0⦌) :
    (∃ k : K _⦋0⦌, (simplicialLeftConeDiagram.app K).app (op ⦋0⦌) k = z) ∨
      z = simplicialLeftConeVertex K := by
  rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u}) K z with ⟨a, rfl⟩ | ⟨k, rfl⟩
  · right
    have ha : (SSet.const a : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 Δ[0] :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have h := congrArg (fun v : (Δ[0] : SSet.{u}) ⟶ Δ[0] ↦
      SSet.yonedaEquiv (v ≫ simplicialLeftConePoint.app K)) ha
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Category.id_comp] at h
    exact h
  · exact Or.inl ⟨k, rfl⟩

/-! ### Limits of eventually constant towers -/

/-- Translation `n ↦ n + k` of `ℤ_{≥ 0}`. -/
private abbrev natShift (k : ℕ) : ULift.{u} ℕ ⥤ ULift.{u} ℕ :=
  (show Monotone (fun x : ULift.{u} ℕ ↦ (ULift.up (x.down + k) : ULift.{u} ℕ)) from
    fun _ _ h ↦ show _ ≤ _ from Nat.add_le_add_right h k).functor

/-- The induced map of `N(ℤ_{≥ 0})^op`. -/
private abbrev pretowerShift (k : ℕ) : (nerve (ULift.{u} ℕ)).op ⟶ (nerve (ULift.{u} ℕ)).op :=
  opFunctor.map (nerveMap (natShift.{u} k))

private theorem isCofinal_nerveMap_natShift (k : ℕ) : IsCofinal (nerveMap (natShift.{u} k)) := by
  rw [isCofinal_nerveMap_iff]
  intro d
  let c : StructuredArrow d (natShift.{u} k) :=
    StructuredArrow.mk (Y := ULift.up (d.down - k))
      (homOfLE (show d.down ≤ d.down - k + k by omega))
  refine isWeaklyContractible_nerve_of_isInitial (c := c) ?_
  refine IsInitial.ofUniqueHom (fun Y ↦ StructuredArrow.homMk (homOfLE ?_) (Subsingleton.elim _ _))
    (fun Y f ↦ ?_)
  · have h : d ≤ (natShift k).obj Y.right := leOfHom Y.hom
    change d.down ≤ Y.right.down + k at h
    change d.down - k ≤ Y.right.down
    omega
  · ext
    exact Subsingleton.elim _ _

private theorem isCofinal_op_pretowerShift (k : ℕ) :
    IsCofinal (opFunctor.map (pretowerShift.{u} k)) := by
  let e := opFunctorCompOpFunctorIso.{u}
  have h : opFunctor.map (pretowerShift.{u} k) =
      (e.app (nerve (ULift.{u} ℕ))).hom ≫ nerveMap (natShift.{u} k) ≫
        (e.app (nerve (ULift.{u} ℕ))).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact e.hom.naturality (nerveMap (natShift.{u} k))
  rw [h]
  exact (isCofinal_of_isIso _).comp ((isCofinal_nerveMap_natShift k).comp (isCofinal_of_isIso _))

private theorem isWeaklyContractible_nerveULiftNatOp :
    IsWeaklyContractible (nerve (ULift.{u} ℕ)).op := by
  rw [isWeaklyContractible_op_iff]
  refine isWeaklyContractible_nerve_of_isInitial (c := (ULift.up 0 : ULift.{u} ℕ)) ?_
  exact IsInitial.ofUniqueHom (fun Y ↦ homOfLE (show 0 ≤ Y.down from Nat.zero_le _))
    (fun _ _ ↦ Subsingleton.elim _ _)

private theorem opObjEquiv_opFunctor_map_nerveMap_obj_zero {P Q : Type u} [Preorder P]
    [Preorder Q] (F : P ⥤ Q) (x : (nerve P).op _⦋0⦌) :
    (SSet.opObjEquiv ((opFunctor.map (nerveMap F)).app (op ⦋0⦌) x)).obj 0 =
      F.obj ((SSet.opObjEquiv x).obj 0) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem le_vertex_towerConeChart_shift (k : ℕ)
    (w : (simplicialLeftCone (nerve (ULift.{u} ℕ)).op) _⦋0⦌) :
    ((ULift.up k : ULift.{u} ℕ) : postnikovPoset.{u}) ≤ postnikovIndexVertex
      (towerConeChart.app (op ⦋0⦌)
        ((simplicialLeftConeFunctor.map (pretowerShift.{u} k)).app (op ⦋0⦌) w)) := by
  rcases simplicialLeftCone_vertex_cases w with ⟨v, rfl⟩ | rfl
  · have hnat := congr_app (simplicialLeftConeDiagram.naturality (pretowerShift.{u} k)) (op ⦋0⦌)
    have hv := ConcreteCategory.congr_hom hnat v
    simp only [Functor.id_map, NatTrans.comp_app, ConcreteCategory.comp_apply] at hv
    rw [← hv]
    have hb := ConcreteCategory.congr_hom
      (congr_app (EndpointChain.topFlagLeftConeChart_base (ULift.{u} ℕ)) (op ⦋0⦌))
      ((pretowerShift.{u} k).app (op ⦋0⦌) v)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hb
    erw [hb]
    unfold postnikovIndexVertex
    refine le_of_le_of_eq ?_ (opObjEquiv_opFunctor_map_nerveMap_obj_zero
      (EndpointChain.withTopInclusion (ULift.{u} ℕ)) _).symm
    refine le_of_le_of_eq ?_ (congrArg (EndpointChain.withTopInclusion (ULift.{u} ℕ)).obj
      (opObjEquiv_opFunctor_map_nerveMap_obj_zero (natShift.{u} k) v).symm)
    exact WithTop.coe_le_coe.2 (show (ULift.up k : ULift.{u} ℕ) ≤
      ULift.up (((SSet.opObjEquiv v).obj 0).down + k) from Nat.le_add_left _ _)
  · rw [simplicialLeftConeVertex_map]
    have ha := congrArg SSet.yonedaEquiv towerConeChart_apex
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at ha
    change ((ULift.up k : ULift.{u} ℕ) : postnikovPoset.{u}) ≤
      postnikovIndexVertex (towerConeChart.app (op ⦋0⦌) (SSet.yonedaEquiv _))
    rw [ha]
    exact le_top

set_option backward.isDefEq.respectTransparency false in
/-- A tower whose transition edges between stages `≥ k` (including `∞`) are equivalences is a
limit diagram. -/
theorem isLimitDiagram_towerConeChart_of_isEquivalenceEdge {X : SSet.{u}} [X.Quasicategory]
    (G : postnikovIndex.{u} ⟶ X) (k : ℕ)
    (hG : ∀ {b a : postnikovPoset.{u}} (h : b ≤ a),
      ((ULift.up k : ULift.{u} ℕ) : postnikovPoset.{u}) ≤ b →
        IsEquivalenceEdge (postnikovIndexEdge h ≫ G)) :
    IsLimitDiagram (towerConeChart.{u} ≫ G) := by
  refine (isLimitDiagram_restrict_iff_of_op_cofinal (isCofinal_op_pretowerShift k) _).2 ?_
  change IsLimitDiagram
    (simplicialLeftConeFunctor.map (pretowerShift.{u} k) ≫ towerConeChart.{u} ≫ G)
  refine isLimitDiagram_of_forall_isEquivalenceEdge isWeaklyContractible_nerveULiftNatOp
    _ (fun ε ↦ ?_)
  obtain ⟨b, a, h, hε⟩ := eq_postnikovIndexEdge
    (ε ≫ simplicialLeftConeFunctor.map (pretowerShift.{u} k) ≫ towerConeChart)
  have hb : ((ULift.up k : ULift.{u} ℕ) : postnikovPoset.{u}) ≤ b := by
    have h1 := postnikovIndexEdge_app_zero h 1
    simp only [one_ne_zero, ite_false] at h1
    rw [← h1, ← hε]
    exact le_vertex_towerConeChart_shift k _
  have hG' := hG h hb
  rw [← hε] at hG'
  simp only [Category.assoc] at hG'
  exact hG'

/-! ### Edges and vertices of towers -/

private theorem δ_one_yonedaEquiv {Y : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ Y) :
    Y.δ 1 (SSet.yonedaEquiv f) = f.app (op ⦋0⦌) (iv 0) := by
  have h := stdSimplex.δ_comp_yonedaEquiv_symm (SSet.yonedaEquiv f) (1 : Fin 2)
  rw [Equiv.symm_apply_apply, stdSimplex.δ_one_eq_const, SSet.const_comp] at h
  have h' := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
  exact h'.symm

private theorem δ_zero_yonedaEquiv {Y : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ Y) :
    Y.δ 0 (SSet.yonedaEquiv f) = f.app (op ⦋0⦌) (iv 1) := by
  have h := stdSimplex.δ_comp_yonedaEquiv_symm (SSet.yonedaEquiv f) (0 : Fin 2)
  rw [Equiv.symm_apply_apply, stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
  have h' := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
  exact h'.symm

/-- The edge of `Y` given by a map `Δ¹ ⟶ Y`, with its endpoints written as values. -/
private def edgeOf {Y : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ Y) :
    Edge (f.app (op ⦋0⦌) (iv 0)) (f.app (op ⦋0⦌) (iv 1)) :=
  Edge.mk (SSet.yonedaEquiv f) (δ_one_yonedaEquiv f) (δ_zero_yonedaEquiv f)

private theorem uncurry_functionSpaceVertex' {K C : SSet.{u}} (g : K ⟶ C) :
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K C g)) = fst _ _ ≫ g := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [h, Category.id_comp] using
    LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint g Δ[0]

private theorem towerVertexDiagram_functionSpaceVertexEquiv {X : SSet.{u}}
    (g : postnikovIndex.{u} ⟶ X) :
    towerVertexDiagram (functionSpaceVertexEquiv postnikovIndex.{u} X g) = g := by
  unfold towerVertexDiagram
  rw [uncurry_functionSpaceVertex', CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

private theorem towerEvalTop_eq_evalAtVertex (X : SSet.{u}) :
    towerEvalTop X = evalAtVertex postnikovTopVertex.{u} X := by
  rw [← Category.id_comp (towerEvalTop X), comp_towerEvalTop, ← comp_evalAtVertex,
    Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem evalAtVertex_pre' {I J C : SSet.{u}} (i : J ⟶ I) (t : J _⦋0⦌) :
    (pre i).app C ≫ evalAtVertex t C = evalAtVertex (i.app (op ⦋0⦌) t) C := by
  let F := (ihom I).obj C
  have h : uncurry ((pre i).app C) = (i ▷ F) ≫ (ihom.ev I).app C := by
    rw [← Category.id_comp ((pre i).app C), uncurry_pre_app, uncurry_id_eq_ev]
  rw [comp_evalAtVertex, h, ← Category.id_comp (evalAtVertex (i.app (op ⦋0⦌) t) C),
    comp_evalAtVertex]
  simp only [uncurry_id_eq_ev, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp]
  · simp

/-- The bijectivity in the universal property of a localization, for every target object. -/
private theorem bijective_comp_of_isLocalizationMorphism {C : SSet.{u}} [C.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory} {a b : C _⦋0⦌} (e : Edge a b)
    (h : IsLocalizationMorphism P (SSet.yonedaEquiv.symm e.edge)) (z : C.HomotopyCategory)
    (hz : P z) :
    Function.Bijective fun s : HomotopyCategory.mk b ⟶ z ↦ HomotopyCategory.homMk e ≫ s := by
  cases z with
  | mk z => exact h.bijective_homMk_comp hz

/-! ### Stages of a family of Postnikov towers -/

section Stages

variable {X : SSet.{u}} (Φ : postnikovIndex.{u} ⟶ (postnikovTowers X : SSet.{u}))

/-- The Postnikov tower at a vertex of a family of Postnikov towers. -/
private noncomputable def stageTower (x : postnikovIndex.{u} _⦋0⦌) : postnikovIndex.{u} ⟶ X :=
  (functionSpaceVertexEquiv postnikovIndex.{u} X).symm ((Φ ≫ (postnikovTowers X).ι).app (op ⦋0⦌) x)

private theorem isPostnikovTower_stageTower (x : postnikovIndex.{u} _⦋0⦌) :
    IsPostnikovTower (stageTower Φ x) := by
  have hmem := (Φ.app (op ⦋0⦌) x).property
  rw [mem_fullSubcategory_obj_zero (postnikovTowerProperty X)] at hmem
  have h := towerVertexDiagram_functionSpaceVertexEquiv (stageTower Φ x)
  unfold stageTower at h ⊢
  rw [Equiv.apply_symm_apply] at h
  rw [← h]
  exact hmem

private theorem stageTower_app (x y : postnikovIndex.{u} _⦋0⦌) :
    (stageTower Φ x).app (op ⦋0⦌) y =
      (Φ ≫ (postnikovTowers X).ι ≫ evalAtVertex y X).app (op ⦋0⦌) x := by
  rw [← evalAtVertex_app_functionSpaceVertexEquiv, stageTower, Equiv.apply_symm_apply]
  rfl

/-- In a family of Postnikov towers lying over a Postnikov tower, the stage `m` is an
equivalence along every edge whose target has index at least `m`. -/
private theorem isEquivalenceEdge_stage [X.Quasicategory]
    (hF : IsPostnikovTower (Φ ≫ postnikovEvalTop X))
    (m : ℕ) {b a : postnikovPoset.{u}} (hba : b ≤ a)
    (hb : ((ULift.up m : ULift.{u} ℕ) : postnikovPoset.{u}) ≤ b) :
    IsEquivalenceEdge (postnikovIndexEdge hba ≫
      Φ ≫ (postnikovTowers X).ι ≫ evalAtVertex (postnikovNatVertex.{u} m) X) := by
  obtain rfl | hlt := eq_or_lt_of_le hba
  · rw [postnikovIndexEdge_refl, SSet.const_comp]
    exact isEquivalenceEdge_const _
  obtain ⟨m', rfl⟩ : ∃ m' : ℕ, b = ((ULift.up m' : ULift.{u} ℕ) : postnikovPoset.{u}) := by
    rcases b with _ | b
    · exact absurd hlt (not_lt_of_ge le_top)
    · exact ⟨b.down, rfl⟩
  have hmm' : (ULift.up m : ULift.{u} ℕ) ≤ ULift.up m' := WithTop.coe_le_coe.1 hb
  change m ≤ m' at hmm'
  have hloc : IsLocalizationMorphism (truncatedObjectProperty (m' : ℤ) X)
      (postnikovIndexEdge hba ≫ Φ ≫ postnikovEvalTop X) := by
    rcases a with _ | a
    · exact hF m'
    · have hle : (ULift.up m' : ULift.{u} ℕ) ≤ a := WithTop.coe_le_coe.1 hba
      change m' ≤ a.down at hle
      exact hF.isLocalizationMorphism_natToNat hle
  let e := postnikovIndexEdge hba
  let ι := (postnikovTowers X).ι
  let x₀ := e.app (op ⦋0⦌) (iv 0)
  let x₁ := e.app (op ⦋0⦌) (iv 1)
  let T₀ := stageTower Φ x₀
  let T₁ := stageTower Φ x₁
  have hv (x : postnikovIndex.{u} _⦋0⦌) :
      (Φ ≫ ι).app (op ⦋0⦌) x = functionSpaceVertexEquiv _ X (stageTower Φ x) := by
    rw [stageTower, Equiv.apply_symm_apply]
  let h : Edge (functionSpaceVertexEquiv _ X T₀) (functionSpaceVertexEquiv _ X T₁) :=
    (edgeOf (e ≫ Φ ≫ ι)).ofEq (hv x₀) (hv x₁)
  let top := postnikovTopVertex.{u}
  let nat := postnikovNatVertex.{u} m
  let ε : Edge top nat :=
    (edgeOf (postnikovTopToNatEdge.{u} m)).ofEq (postnikovIndexEdge_zero _)
      (postnikovIndexEdge_one _)
  have hnat := functionSpaceEdgeValue_naturality h ε
  have hε (T : postnikovIndex.{u} ⟶ X) :
      SSet.yonedaEquiv.symm (ε.map T).edge = postnikovTopToNatEdge.{u} m ≫ T := by
    rw [Equiv.symm_apply_eq, SSet.yonedaEquiv_comp]
    rfl
  have hval (y : postnikovIndex.{u} _⦋0⦌) :
      (functionSpaceEdgeValue h y).edge =
        SSet.yonedaEquiv (e ≫ Φ ≫ ι ≫ evalAtVertex y X) := by
    rw [functionSpaceEdgeValue_edge]
    have hassoc : e ≫ Φ ≫ ι ≫ evalAtVertex y X = (e ≫ Φ ≫ ι) ≫ evalAtVertex y X := by
      simp only [Category.assoc]
    rw [hassoc, SSet.yonedaEquiv_comp]
    rfl
  have hPost₀ := isPostnikovTower_stageTower Φ x₀
  have hPost₁ := isPostnikovTower_stageTower Φ x₁
  have hiso : IsIso (HomotopyCategory.homMk (functionSpaceEdgeValue h nat)) := by
    refine isIso_of_comp_eq_of_bijective (truncatedObjectProperty (m : ℤ) X)
      (φ := HomotopyCategory.homMk (ε.map T₀))
      (φ' := HomotopyCategory.homMk (functionSpaceEdgeValue h top) ≫
        HomotopyCategory.homMk (ε.map T₁))
      (by exact hPost₀.isTruncatedObject m) (by exact hPost₁.isTruncatedObject m)
      (fun z hz ↦ ?_) (fun z hz ↦ ?_) hnat
    · refine bijective_comp_of_isLocalizationMorphism (ε.map T₀) ?_ z hz
      rw [hε]
      exact hPost₀ m
    · have hcomp : (fun s : HomotopyCategory.mk (T₁.app (op ⦋0⦌) nat) ⟶ z ↦
          (HomotopyCategory.homMk (functionSpaceEdgeValue h top) ≫
            HomotopyCategory.homMk (ε.map T₁)) ≫ s) =
          (fun s ↦ HomotopyCategory.homMk (functionSpaceEdgeValue h top) ≫ s) ∘
            (fun s ↦ HomotopyCategory.homMk (ε.map T₁) ≫ s) := by
        funext s
        simp only [Function.comp_apply, Category.assoc]
      rw [hcomp]
      refine Function.Bijective.comp ?_ (bijective_comp_of_isLocalizationMorphism (ε.map T₁)
        (by rw [hε]; exact hPost₁ m) z hz)
      refine bijective_comp_of_isLocalizationMorphism (P := truncatedObjectProperty (m' : ℤ) X)
        (functionSpaceEdgeValue h top) ?_ z ?_
      · rw [hval, Equiv.symm_apply_apply, ← towerEvalTop_eq_evalAtVertex]
        exact hloc
      · cases z with
        | mk z => exact IsTruncatedObject.mono (by exact_mod_cast hmm') hz
  unfold IsEquivalenceEdge
  refine isIso_homMk_of_edge_eq _ _ ?_ hiso
  rw [hval]
  rfl

end Stages

/-! ### Postnikov towers as limits -/

private theorem towerConeBase_app (t : (nerve (ULift.{u} ℕ)).op _⦋0⦌) :
    (simplicialLeftConeDiagram.app (nerve (ULift.{u} ℕ)).op ≫ towerConeChart.{u}).app (op ⦋0⦌) t =
      postnikovNatVertex.{u} ((SSet.opObjEquiv t).obj 0).down := by
  rw [towerConeChart, EndpointChain.topFlagLeftConeChart_base, postnikovNatVertex,
    ← postnikovIndexVertex_eq_iff]
  exact opObjEquiv_opFunctor_map_nerveMap_obj_zero _ t

set_option backward.isDefEq.respectTransparency false in
/-- **Postnikov towers are limit diagrams** (the argument of HTT Remark 5.5.6.25).
Let `X` be an ∞-category whose truncation subcategories `τ≤n X` are reflective. Suppose that
restricting Postnikov towers along `N(ℤ_{≥ 0})^op ⊆ N(ℤ_{≥ 0}^∞)^op` is fully faithful. Then
every Postnikov tower `F` in `X`, viewed as a cone `Δ⁰ ⋆ N(ℤ_{≥ 0})^op ⟶ X` with cone point
`F(∞)`, is a limit diagram. -/
theorem isLimitDiagram_towerConeChart_of_isPostnikovTower {X : SSet.{u}} [X.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X))
    (hFF : SimplicialMap.IsFullyFaithful ((postnikovTowers X).ι ≫
      (pre (simplicialLeftConeDiagram.app (nerve (ULift.{u} ℕ)).op ≫ towerConeChart.{u})).app X))
    {F : postnikovIndex.{u} ⟶ X} (hF : IsPostnikovTower F) :
    IsLimitDiagram (towerConeChart.{u} ≫ F) := by
  have htriv : (MorphismProperty.monomorphisms SSet.{u}).rlp (postnikovEvalTop X) := by
    rw [SSet.rlp_monomorphisms]
    exact trivialKanFibrations_postnikovEvalTop hTrunc
  have hl := htriv (⊥ : postnikovIndex.{u}.Subcomplex).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to _) (⊥ : postnikovIndex.{u}.Subcomplex).ι
      (postnikovEvalTop X) F := ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  let Φ := sq.lift
  have hΦ : Φ ≫ postnikovEvalTop X = F := sq.fac_right
  have hFΦ : IsPostnikovTower (Φ ≫ postnikovEvalTop X) := hΦ.symm ▸ hF
  have hev := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (isCategoricalEquivalence_postnikovEvalTop hTrunc)
  rw [← hΦ, ← Category.assoc, isLimitDiagram_comp_iff_of_isCategoricalEquivalence hev]
  refine isLimitDiagram_of_fullyFaithful hFF _ ?_
  refine isLimitDiagram_functor_of_pointwise _ (fun t ↦ ?_)
  simp only [Category.assoc]
  rw [evalAtVertex_pre', towerConeBase_app]
  exact isLimitDiagram_towerConeChart_of_isEquivalenceEdge _ _
    (fun hba hb ↦ isEquivalenceEdge_stage Φ hFΦ _ hba hb)

/-- A localization morphism whose source already has the property is an equivalence. -/
private theorem isEquivalenceEdge_of_isLocalizationMorphism {C : SSet.{u}} [C.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory} {f : (Δ[1] : SSet.{u}) ⟶ C}
    (hf : IsLocalizationMorphism P f) (hsrc : P (HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 0)))) :
    IsEquivalenceEdge f := by
  have hf' : IsLocalizationMorphism P (SSet.yonedaEquiv.symm (edgeOf f).edge) := by
    change IsLocalizationMorphism P (SSet.yonedaEquiv.symm (SSet.yonedaEquiv f))
    rwa [Equiv.symm_apply_apply]
  have hiso : IsIso (HomotopyCategory.homMk (edgeOf f)) :=
    isIso_of_comp_eq_of_bijective P (φ := 𝟙 _) (φ' := HomotopyCategory.homMk (edgeOf f))
      hsrc hf.1 (fun z _ ↦ ⟨fun s t h ↦ by simpa only [Category.id_comp] using h,
        fun s ↦ ⟨s, Category.id_comp s⟩⟩)
      (fun z hz ↦ bijective_comp_of_isLocalizationMorphism (edgeOf f) hf' z hz)
      (Category.id_comp _)
  exact isIso_homMk_of_edge_eq (edgeOf f) _ rfl hiso

/-- **Bounded case.** In an ∞-category all of whose objects are `k`-truncated, every Postnikov
tower is a limit diagram. -/
theorem isLimitDiagram_towerConeChart_of_isPostnikovTower_of_isTruncatedObject {X : SSet.{u}}
    [X.Quasicategory] (k : ℕ) (hX : ∀ x : X _⦋0⦌, IsTruncatedObject (k : ℤ) x)
    {F : postnikovIndex.{u} ⟶ X} (hF : IsPostnikovTower F) :
    IsLimitDiagram (towerConeChart.{u} ≫ F) := by
  refine isLimitDiagram_towerConeChart_of_isEquivalenceEdge F k (fun {b a} hba hb ↦ ?_)
  obtain rfl | hlt := eq_or_lt_of_le hba
  · rw [postnikovIndexEdge_refl, SSet.const_comp]
    exact isEquivalenceEdge_const _
  obtain ⟨m', rfl⟩ : ∃ m' : ℕ, b = ((ULift.up m' : ULift.{u} ℕ) : postnikovPoset.{u}) := by
    rcases b with _ | b
    · exact absurd hlt (not_lt_of_ge le_top)
    · exact ⟨b.down, rfl⟩
  have hkm' : (ULift.up k : ULift.{u} ℕ) ≤ ULift.up m' := WithTop.coe_le_coe.1 hb
  change k ≤ m' at hkm'
  have hloc : IsLocalizationMorphism (truncatedObjectProperty (m' : ℤ) X)
      (postnikovIndexEdge hba ≫ F) := by
    rcases a with _ | a
    · exact hF m'
    · have hle : (ULift.up m' : ULift.{u} ℕ) ≤ a := WithTop.coe_le_coe.1 hba
      change m' ≤ a.down at hle
      exact hF.isLocalizationMorphism_natToNat hle
  exact isEquivalenceEdge_of_isLocalizationMorphism hloc
    (IsTruncatedObject.mono (by exact_mod_cast hkm') (hX _))

end

end HigherToposTheory
