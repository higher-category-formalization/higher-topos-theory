module

public import HigherToposTheory.Chapter6.NToposSheafEquivalence
public import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesTopologicalLocalization

import all HigherToposTheory.Chapter6.EfficientGroupoidRelations
import all HigherToposTheory.Chapter6.GroupoidObjects
import all HigherToposTheory.Chapter6.NToposKernelPairTruncation
import all HigherToposTheory.Chapter6.PullbackObjects
import all HigherToposTheory.Chapter6.SquareShapeComparison
import all HigherToposTheory.Chapter6.TruncatedSubcategoryLocalMorphisms
import all HigherToposTheory.Chapter6.UniversalColimitsLocalization
import all HigherToposTheory.Chapter6.ZeroToposTheorem
import HigherToposTheory.Chapter2.NCategoryTruncation
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.TruncationReflection
import HigherToposTheory.Chapter6.EffectiveEpimorphismPullbacks
import HigherToposTheory.Chapter6.EffectiveEpimorphisms
import HigherToposTheory.Chapter6.GiraudAxiomsFromDescent
import HigherToposTheory.Chapter6.InfinityToposDescent
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.LeftExactAt
import HigherToposTheory.Chapter6.NToposGiraudAxioms
import HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SlicePullbackComparison
import HigherToposTheory.Chapter6.SmallColimitDescent
import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison
import HigherToposTheory.Chapter6.TruncationConnectivityDescent

/-!
# Site recognition for truncations of ∞-topoi

For any ∞-topos `Y : SSet.{u + 1}` (`IsInfinityTopos.{u, u + 1} Y`) and any `n : ℕ`, this module
establishes that the `n`-topos `τ≤n-1 Y` is categorically equivalent to `Shv≤n-1(C, J)` for a small
`n`-category `C : SSet.{u}` admitting finite limits and a Grothendieck topology `J` on `C`
(`exists_categoricalEquivalences_truncatedSiteSheaves`, implication `(2) ⇒ (1)` of
[HTT Theorem 6.4.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=658)).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Universal small colimits in `τ≤m Y` -/

/-- **Universal small colimits in `τ≤m Y`** for any ∞-topos `Y : SSet.{u + 1}` and `-2 ≤ m`. -/
theorem hasSmallUniversalColimits_truncatedObjects {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) {m : ℤ} (hm : -2 ≤ m) :
    let : (truncatedObjects m Y : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    HasSmallUniversalColimits.{u + 1, u} (truncatedObjects m Y : SSet.{u + 1}) := by
  let X := (truncatedObjects m Y : SSet.{u + 1})
  let ι := (truncatedObjects m Y).ι
  let ιArr := (ihom (Δ[1] : SSet.{u + 1})).map ι
  let : X.Quasicategory := fullSubcategory_quasicategory _
  have hYfin : AdmitsFiniteColimits Y.op := hY.admitsFiniteColimits_op
  have hXfin : AdmitsFiniteColimits X.op := admitsFiniteColimits_op_truncatedObjects hYfin m
  have hCartX : IsCartesianFibration (arrowEndpoint X 1) :=
    isCartesianFibration_arrowTarget_iff_cospanLimits.2 fun p ↦
      admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hXfin (Λ[2, 2] : SSet.{u + 1}) p
  have hColimX : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ c, IsInfinityColimit d c := fun K _ d ↦ by
    obtain ⟨c, hcBase, hc⟩ :=
      TruncatedSubcategoryLocalMorphisms.admitsColimitsOfShape_truncatedObjects hY hm d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hcBase⟩,
      (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hc
  refine ((hasSmallUniversalColimits_tfae.{u + 1, u} hCartX hColimX).out 1 5).2 ?_
  intro K hKSmall α hαCart hq
  let p := α ≫ arrowEndpoint X 0
  let q := α ≫ arrowEndpoint X 1
  have hEndComm (i : Fin 2) : ιArr ≫ arrowEndpoint Y i = arrowEndpoint X i ≫ ι :=
    LeanFormalizations.Quasicategories.arrowEndpoint_postcomp i ι
  have hαYCart : IsCartesianTransformation (α ≫ ιArr) := by
    rw [isCartesianTransformation_iff_cartesianEdges] at hαCart ⊢
    intro e
    rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram, ← Category.assoc,
      arrowCoherentSquare_ihom_map]
    have he := (isCartesianEdge_arrowTarget_iff_isLimitDiagram (e ≫ α)).1 (hαCart e)
    exact (isLeftExact_truncatedObjects_ι hYfin m).isLimitDiagram_postcomp
      (inferInstanceAs (SSet.Finite (Λ[2, 2] : SSet.{u + 1}))) he
  let dq : K ⟶ X := simplicialRightConeDiagram.app K ≫ q
  let dp : K ⟶ X := simplicialRightConeDiagram.app K ≫ p
  obtain ⟨qY, hqYBase, hqYColim⟩ := hY.admitsSmallColimits (K := K) (dq ≫ ι)
  obtain ⟨QT, hQT0Raw, hQT1Raw⟩ :=
    exists_joinInterval_of_isColimitDiagram
      qY (q ≫ ι) hqYBase (by rw [← Category.assoc]; rfl) hqYColim
  have hQT0 : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ QT = qY := hQT0Raw
  have hQT1 : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ QT = q ≫ ι := hQT1Raw
  have hQTBase : simplicialJoinInl K (Δ[1] : SSet.{u + 1}) ≫ QT = dq ≫ ι := by
    have h1 : simplicialJoinInl K (Δ[1] : SSet.{u + 1}) =
        simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫
          simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) :=
      (simplicialJoinInl_naturality (𝟙 K) (stdSimplex.δ (1 : Fin 2))).symm
    rw [h1, Category.assoc, hQT0]
    exact hqYBase
  let uT : (Δ[1] : SSet.{u + 1}) ⟶ Y := simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ QT
  have huTConn : IsNConnective (connectivityDegreeOfInt (m + 1)) (Edge.mk' (SSet.yonedaEquiv uT)) :=
    (TruncatedSubcategoryLocalMorphisms.isColimitDiagram_truncatedObjects_iff_isNConnective
      hY hm hqYBase hqYColim rfl QT hQTBase hQT0 hQT1).1 hq
  have hαYOver : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ QT =
      (α ≫ ιArr) ≫ arrowEndpoint Y 1 := by
    rw [Category.assoc, hEndComm 1, ← Category.assoc, hQT1]
  obtain ⟨Γ, hΓ1, hΓOver, hΓCart⟩ := exists_cartesianTransformation_joinInterval
    hY.connectivityAmbient.isCartesianFibration (α ≫ ιArr) hαYCart QT hαYOver
  let QP := Γ ≫ arrowEndpoint Y 0
  let pY := simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ QP
  have hQP1 : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ QP = p ≫ ι := by
    dsimp only [QP]
    rw [← Category.assoc, hΓ1, Category.assoc, hEndComm 0, ← Category.assoc]
  have hQPBase : simplicialJoinInl K (Δ[1] : SSet.{u + 1}) ≫ QP = dp ≫ ι := by
    have h1 : simplicialJoinInl K (Δ[1] : SSet.{u + 1}) =
        simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫
          simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) :=
      (simplicialJoinInl_naturality (𝟙 K) (stdSimplex.δ (0 : Fin 2))).symm
    rw [h1, Category.assoc, hQP1, ← Category.assoc]
    rfl
  have hpYBase : simplicialRightConeDiagram.app K ≫ pY = dp ≫ ι := by
    dsimp only [pY]
    rw [← Category.assoc]
    have h1 : simplicialRightConeDiagram.app K ≫
        simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) =
        simplicialJoinInl K (Δ[1] : SSet.{u + 1}) :=
      simplicialJoinInl_naturality (𝟙 K) (stdSimplex.δ (1 : Fin 2))
    rw [h1, hQPBase]
  have hpYColim : IsColimitDiagram pY := by
    let Γ₀ := simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ Γ
    have hΓ₀Cart : IsCartesianTransformation Γ₀ := hΓCart.precomp _
    have hΓ₀Tgt : IsColimitDiagram (Γ₀ ≫ arrowEndpoint Y 1) := by
      dsimp only [Γ₀]
      rw [Category.assoc, hΓOver, hQT0]
      exact hqYColim
    have hYColim : ∀ (A : SSet.{u + 1}) [FunctorToTypes.Small.{u} A] (d : A ⟶ Y),
        ∃ c, IsInfinityColimit d c := fun A _ d ↦ by
      obtain ⟨c, hcBase, hc⟩ := hY.admitsSmallColimits d
      exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hcBase⟩,
        (isInfinityColimit_iff_isColimitDiagram d _).2 (by rw [Equiv.apply_symm_apply]; exact hc)⟩
    have hUnivY := ((hasSmallUniversalColimits_tfae.{u + 1, u}
      hY.connectivityAmbient.isCartesianFibration hYColim).out 1 5).1
        hY.hasSmallUniversalColimits_anyUniverse
    exact hUnivY K Γ₀ hΓ₀Cart hΓ₀Tgt
  let eApex : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y :=
    simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ Γ
  have heApexCart : IsCartesianEdge (arrowEndpoint Y 1) eApex :=
    (isCartesianTransformation_iff_cartesianEdges Γ).1 hΓCart _
  let eApexEdge := Edge.mk' (SSet.yonedaEquiv eApex)
  have hSqPb : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm eApexEdge.edge)) := by
    rw [Edge.mk'_edge, Equiv.symm_apply_apply]
    exact (isCartesianEdge_arrowTarget_iff_isPullbackSquare eApex).1 heApexCart
  have hSwapSq := (isSquareWithSides_uncurry_edge eApexEdge).swapSelfProduct
  have huTEdge : (eApexEdge.map (arrowEndpoint Y 1)).edge = (Edge.mk' (SSet.yonedaEquiv uT)).edge := by
    rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp]
    dsimp only [eApex, uT]
    rw [Category.assoc, hΓOver]
  have huPEdge : (eApexEdge.map (arrowEndpoint Y 0)).edge =
      (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ QP))).edge := by
    rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp]
    rfl
  have huPConn : IsNConnective (connectivityDegreeOfInt (m + 1))
      (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ QP))) :=
    (isNConnective_iff_of_edge_eq huPEdge _).1
      (hY.connectivityAmbient.isNConnective_of_isPullbackSquare
        ((isPullbackSquare_swap _).2 hSqPb) hSwapSq
        ((isNConnective_iff_of_edge_eq huTEdge _).2 huTConn))
  exact (TruncatedSubcategoryLocalMorphisms.isColimitDiagram_truncatedObjects_iff_isNConnective
    hY hm hpYBase hpYColim rfl QP hQPBase rfl hQP1).2 huPConn

/-! ### Section 2: Binary-product uniqueness in `hY` and `n`-efficient groupoids in `τ≤n-1 Y` -/

private theorem categoricalEquivalences_of_trivialKanFibrations {A B : SSet.{u}} {f : A ⟶ B}
    (hf : trivialKanFibrations f) : categoricalEquivalences f := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf
  exact categoricalEquivalence_of_rlp_monomorphisms hf

/-- `twoPoints = Δ[0] ⨿ Δ[0]` is isomorphic to `nerve (Discrete (ULift Bool))`. -/
private def twoPointsIsoNerveBool :
    (twoPoints : SSet.{u}) ≅ nerve (Discrete (ULift.{u} Bool)) := by
  let pt0 : (nerve (Discrete (ULift.{u} Bool))) _⦋0⦌ :=
    discreteVertex (ULift.up false)
  let pt1 : (nerve (Discrete (ULift.{u} Bool))) _⦋0⦌ :=
    discreteVertex (ULift.up true)
  let hom : (twoPoints : SSet.{u}) ⟶ nerve (Discrete (ULift.{u} Bool)) :=
    coprod.desc (SSet.const pt0) (SSet.const pt1)
  let ptΔ (n : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{u}).obj n :=
    stdSimplex.objEquiv.symm (SimplexCategory.const _ ⦋0⦌ 0)
  have hptΔ {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) : (Δ[0] : SSet.{u}).map φ (ptΔ m) = ptΔ n := by
    apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
    exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  let inv : nerve (Discrete (ULift.{u} Bool)) ⟶ (twoPoints : SSet.{u}) :=
    { app n := TypeCat.ofHom fun σ ↦
        if (σ.obj 0).as.down then
          (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).app n (ptΔ n)
        else
          (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).app n (ptΔ n)
      naturality m n φ := by
        ext σ
        have hconst : (σ.obj (φ.unop.toOrderHom 0)).as.down = (σ.obj 0).as.down := by
          have h0 : (0 : Fin (m.unop.len + 1)) ≤ φ.unop.toOrderHom 0 := Fin.zero_le _
          exact congrArg ULift.down (Discrete.eq_of_hom (σ.map (homOfLE h0))).symm
        change (if (σ.obj (φ.unop.toOrderHom 0)).as.down then _ else _) =
          twoPoints.map φ (if (σ.obj 0).as.down then _ else _)
        rw [hconst]
        cases (σ.obj 0).as.down
        · change (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).app n (ptΔ n) =
            twoPoints.map φ ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).app m (ptΔ m))
          rw [← hptΔ φ]
          exact ConcreteCategory.congr_hom
            ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).naturality φ) (ptΔ m)
        · change (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).app n (ptΔ n) =
            twoPoints.map φ ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).app m (ptΔ m))
          rw [← hptΔ φ]
          exact ConcreteCategory.congr_hom
            ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).naturality φ) (ptΔ m) }
  refine ⟨hom, inv, ?_, ?_⟩
  · apply coprod.hom_ext
    · rw [Category.comp_id, ← Category.assoc, coprod.inl_desc]
      ext n x
      have hx : x = ptΔ n := by
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
        exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      subst hx
      rfl
    · rw [Category.comp_id, ← Category.assoc, coprod.inr_desc]
      ext n x
      have hx : x = ptΔ n := by
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
        exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      subst hx
      rfl
  · apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro σ
    change hom.app n (inv.app n σ) = σ
    have hconst (i : Fin (n.unop.len + 1)) : (σ.obj i).as.down = (σ.obj 0).as.down :=
      congrArg ULift.down (Discrete.eq_of_hom (σ.map (homOfLE (Fin.zero_le i)))).symm
    cases hb : (σ.obj 0).as.down with
    | false =>
      have hinv : inv.app n σ = (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).app n (ptΔ n) := by
        change (if (σ.obj 0).as.down then _ else _) = _; rw [hb]; rfl
      rw [hinv]
      have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inl_desc
        (SSet.const pt0 : (Δ[0] : SSet.{u}) ⟶ _)
        (SSet.const pt1 : (Δ[0] : SSet.{u}) ⟶ _)) n) (ptΔ n)
      refine hcomp.trans ?_
      refine CategoryTheory.Functor.ext (fun i ↦ Discrete.ext (ULift.ext ((hconst i).trans hb |>.symm)))
        (fun _ _ _ ↦ Subsingleton.elim _ _)
    | true =>
      have hinv : inv.app n σ = (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).app n (ptΔ n) := by
        change (if (σ.obj 0).as.down then _ else _) = _; rw [hb]; rfl
      rw [hinv]
      have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inr_desc
        (SSet.const pt0 : (Δ[0] : SSet.{u}) ⟶ _)
        (SSet.const pt1 : (Δ[0] : SSet.{u}) ⟶ _)) n) (ptΔ n)
      refine hcomp.trans ?_
      refine CategoryTheory.Functor.ext (fun i ↦ Discrete.ext (ULift.ext ((hconst i).trans hb |>.symm)))
        (fun _ _ _ ↦ Subsingleton.elim _ _)

private def endpointPairIsoTwoPoints :
    endpointPair.{u} ≅ (twoPoints : SSet.{u}) :=
  let cF : (Δ[0] : SSet.{u}) ⟶ endpointPair.{u} := SSet.const (ULift.up false : endpointPair.{u} _⦋0⦌)
  let cT : (Δ[0] : SSet.{u}) ⟶ endpointPair.{u} := SSet.const (ULift.up true : endpointPair.{u} _⦋0⦌)
  { hom :=
      { app n := TypeCat.ofHom fun b ↦
          if b.down then
            (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).app n
              (stdSimplex.objEquiv.symm (SimplexCategory.const _ ⦋0⦌ 0))
          else
            (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).app n
              (stdSimplex.objEquiv.symm (SimplexCategory.const _ ⦋0⦌ 0))
        naturality m n φ := by
          ext ⟨b⟩
          have hpt : (Δ[0] : SSet.{u}).map φ
              (stdSimplex.objEquiv.symm (SimplexCategory.const _ ⦋0⦌ 0)) =
              stdSimplex.objEquiv.symm (SimplexCategory.const _ ⦋0⦌ 0) := by
            apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
            exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
          cases b
          · change (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).app n _ =
              twoPoints.map φ ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).app m _)
            rw [← hpt]
            exact ConcreteCategory.congr_hom
              ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).naturality φ) _
          · change (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).app n _ =
              twoPoints.map φ ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).app m _)
            rw [← hpt]
            exact ConcreteCategory.congr_hom
              ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).naturality φ) _ }
    inv := coprod.desc cF cT
    hom_inv_id := by
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨b⟩
      cases b
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inl_desc cF cT) n) _
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inr_desc cF cT) n) _
    inv_hom_id := by
      apply coprod.hom_ext
      · rw [Category.comp_id, ← Category.assoc, coprod.inl_desc]
        ext n x
        have hx : x = stdSimplex.objEquiv.symm (SimplexCategory.const _ ⦋0⦌ 0) := by
          apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
          exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
        subst hx; rfl
      · rw [Category.comp_id, ← Category.assoc, coprod.inr_desc]
        ext n x
        have hx : x = stdSimplex.objEquiv.symm (SimplexCategory.const _ ⦋0⦌ 0) := by
          apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
          exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
        subst hx; rfl }

/-- **Uniqueness of morphisms into a binary product in `HomotopyCategory`.** If `s` is a pullback
square over a final object `t` with projections `p₁ : P ⟶ a` and `p₂ : P ⟶ b`, then two morphisms
`u, v : w ⟶ P` in `hY` with the same composites with `p₁` and `p₂` are equal. -/
private theorem pullbackOverFinal_hom_ext {Y : SSet.{u}} [Y.Quasicategory]
    {t : Y _⦋0⦌} (ht : LeanFormalizations.Quasicategories.IsFinal Y t)
    {P a b : Y _⦋0⦌} {p₁ : Edge P a} {p₂ : Edge P b} {atE : Edge a t} {btE : Edge b t}
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Y} (hs : IsPullbackSquare s)
    (hsq : IsSquareWithSides s p₁ p₂ atE btE)
    {w : Y _⦋0⦌} {u v : HomotopyCategory.mk w ⟶ HomotopyCategory.mk P}
    (h1 : u ≫ homMk p₁ = v ≫ homMk p₁) (h2 : u ≫ homMk p₂ = v ≫ homMk p₂) :
    u = v := by
  let π := simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u}) ⟶ Y)
  let : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hπTriv : trivialKanFibrations π :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
  have hπEquiv : SimplicialMap.IsCategoricalEquivalence π :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences π
      (categoricalEquivalences_of_trivialKanFibrations hπTriv)
  have hπHoEquiv : (mapHomotopyCategory π).IsEquivalence :=
    hπEquiv.isEquivalence_mapHomotopyCategory
  obtain ⟨q, ev₁, ev₂, hqLim, -, hev₁, hev₂, hπev₁, hπev₂⟩ :=
    hs.exists_isLimitDiagram_pair hsq
  let eB : nerve (Discrete (ULift.{u} Bool)) ≅ (twoPoints : SSet.{u}) :=
    twoPointsIsoNerveBool.{u}.symm
  let qB : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete (ULift.{u} Bool))) ⟶
      simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ Y) :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ eB.hom) ≫ q
  have hqB : IsProductDiagram qB :=
    (isLimitDiagram_iff_of_iso eB q).1 hqLim
  have hApexEq : limitConeApex qB =
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q) := by
    dsimp only [limitConeApex, qB]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  have hπApex : π.app (op ⦋0⦌) (limitConeApex qB) = P := by
    rw [hApexEq, ← ev₁.src_eq]
    have h := congrArg (Y.δ 1) hπev₁
    rw [Edge.map_edge] at h
    have hnat : Y.δ 1 (π.app (op ⦋1⦌) ev₁.edge) =
        π.app (op ⦋0⦌) ((simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ Y)).δ 1 ev₁.edge) :=
      (NatTrans.naturality_apply π (SimplexCategory.δ (1 : Fin 2)).op ev₁.edge).symm
    rw [hnat] at h
    exact h.trans p₁.src_eq
  let z := limitConeApex qB
  let iP : (mapHomotopyCategory π).obj (HomotopyCategory.mk z) ≅ HomotopyCategory.mk P :=
    eqToIso ((mapHomotopyCategory_obj_mk π z).trans (congrArg HomotopyCategory.mk hπApex))
  obtain ⟨w', ⟨iw⟩⟩ :=
    Functor.EssSurj.mem_essImage (F := mapHomotopyCategory π) (HomotopyCategory.mk w)
  induction w' using HomotopyCategory.rec with
  | mk w' =>
    let u' : HomotopyCategory.mk w' ⟶ HomotopyCategory.mk z :=
      (mapHomotopyCategory π).preimage (iw.hom ≫ u ≫ iP.inv)
    let v' : HomotopyCategory.mk w' ⟶ HomotopyCategory.mk z :=
      (mapHomotopyCategory π).preimage (iw.hom ≫ v ≫ iP.inv)
    suffices huv' : u' = v' by
      have h := congrArg (mapHomotopyCategory π).map huv'
      simp only [u', v', Functor.map_preimage] at h
      exact (cancel_epi iw.hom).1 ((cancel_mono iP.inv).1 (by simpa [Category.assoc] using h))
    refine hqB.hom_ext fun b ↦ ?_
    apply (mapHomotopyCategory π).map_injective
    simp only [Functor.map_comp, u', v', Functor.map_preimage, mapHomotopyCategory_map_homMk]
    rcases b with ⟨b⟩
    cases b with
    | false =>
      have hLeg : (limitConeLeg qB (discreteVertex (ULift.up false))).edge = ev₁.edge := by
        apply SSet.yonedaEquiv.symm.injective
        rw [limitConeLeg_edge, Equiv.symm_apply_apply, hev₁]
        dsimp only [qB]
        congr 1
        rw [← Category.assoc, ← Functor.map_comp]
        congr 2
        simp only [CategoryTheory.prod_comp, Category.id_comp]
        congr 1
        rw [← Iso.eq_comp_inv]
        apply SSet.yonedaEquiv.injective
        change SSet.yonedaEquiv (SSet.const (discreteVertex (ULift.up false))) =
          SSet.yonedaEquiv ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints) ≫
            twoPointsIsoNerveBool.hom)
        rw [SSet.yonedaEquiv_const]
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app
          (coprod.inl_desc (SSet.const (discreteVertex (ULift.up false)) : (Δ[0] : SSet.{u}) ⟶ _)
            (SSet.const (discreteVertex (ULift.up true)) : (Δ[0] : SSet.{u}) ⟶ _)) (op ⦋0⦌))
          (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
        exact h.symm
      have hLegπ : ((limitConeLeg qB (discreteVertex (ULift.up false))).map π).edge = p₁.edge := by
        rw [Edge.map_edge, hLeg, ← Edge.map_edge, hπev₁]
      have hEq1 : iP.inv ≫ homMk ((limitConeLeg qB (discreteVertex (ULift.up false))).map π) =
          homMk p₁ ≫ eqToHom (by rw [← p₁.tgt_eq, ← hLegπ, Edge.tgt_eq]) := by
        have htarget2 : π.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u}) _ ≫ qB).app (op ⦋0⦌)
            (discreteVertex (ULift.up false))) = a := by
          rw [← ((limitConeLeg qB (discreteVertex (ULift.up false))).map π).tgt_eq, hLegπ, p₁.tgt_eq]
        generalize (limitConeLeg qB (discreteVertex (ULift.up false))).map π = eL at hLegπ ⊢
        dsimp only [iP]
        cases hπApex
        cases htarget2
        simp only [eqToIso_refl, Iso.refl_inv, eqToHom_refl, Category.comp_id]
        change 𝟙 (HomotopyCategory.mk _) ≫ homMk eL = homMk p₁
        rw [Category.id_comp, Edge.ext hLegπ]
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hEq1, ← Category.assoc u,
        ← Category.assoc v, h1]
    | true =>
      have hLeg : (limitConeLeg qB (discreteVertex (ULift.up true))).edge = ev₂.edge := by
        apply SSet.yonedaEquiv.symm.injective
        rw [limitConeLeg_edge, Equiv.symm_apply_apply, hev₂]
        dsimp only [qB]
        congr 1
        rw [← Category.assoc, ← Functor.map_comp]
        congr 2
        simp only [CategoryTheory.prod_comp, Category.id_comp]
        congr 1
        rw [← Iso.eq_comp_inv]
        apply SSet.yonedaEquiv.injective
        change SSet.yonedaEquiv (SSet.const (discreteVertex (ULift.up true))) =
          SSet.yonedaEquiv ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints) ≫
            twoPointsIsoNerveBool.hom)
        rw [SSet.yonedaEquiv_const]
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app
          (coprod.inr_desc (SSet.const (discreteVertex (ULift.up false)) : (Δ[0] : SSet.{u}) ⟶ _)
            (SSet.const (discreteVertex (ULift.up true)) : (Δ[0] : SSet.{u}) ⟶ _)) (op ⦋0⦌))
          (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
        exact h.symm
      have hLegπ : ((limitConeLeg qB (discreteVertex (ULift.up true))).map π).edge = p₂.edge := by
        rw [Edge.map_edge, hLeg, ← Edge.map_edge, hπev₂]
      have hEq2 : iP.inv ≫ homMk ((limitConeLeg qB (discreteVertex (ULift.up true))).map π) =
          homMk p₂ ≫ eqToHom (by rw [← p₂.tgt_eq, ← hLegπ, Edge.tgt_eq]) := by
        have htarget2 : π.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u}) _ ≫ qB).app (op ⦋0⦌)
            (discreteVertex (ULift.up true))) = b := by
          rw [← ((limitConeLeg qB (discreteVertex (ULift.up true))).map π).tgt_eq, hLegπ, p₂.tgt_eq]
        generalize (limitConeLeg qB (discreteVertex (ULift.up true))).map π = eL at hLegπ ⊢
        dsimp only [iP]
        cases hπApex
        cases htarget2
        simp only [eqToIso_refl, Iso.refl_inv, eqToHom_refl, Category.comp_id]
        change 𝟙 (HomotopyCategory.mk _) ≫ homMk eL = homMk p₂
        rw [Category.id_comp, Edge.ext hLegπ]
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hEq2, ← Category.assoc u,
        ← Category.assoc v, h2]

/-- Variant of `IsPullbackSquare.exists_paste` that also records `homMk xb' = homMk xb ≫ homMk bb`. -/
private theorem exists_paste_with_top {C : SSet.{u}} [C.Quasicategory]
    {s₁ s₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs₁ : IsPullbackSquare s₁)
    (hs₂ : IsPullbackSquare s₂) {x a b c b' c' : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    {bb : Edge b b'} {cc : Edge c c'} {bc' : Edge b' c'} {ac' : Edge a c'}
    (h₁ : IsSquareWithSides s₁ xa xb ac bc) (h₂ : IsSquareWithSides s₂ bc bb cc bc')
    (hac : homMk ac ≫ homMk cc = homMk ac') :
    ∃ (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (xb' : Edge x b'), IsPullbackSquare s ∧
      IsSquareWithSides s xa xb' ac' bc' ∧ homMk xb' = homMk xb ≫ homMk bb := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨v₀, v₁, F₁, hF₁, h₁₀, h₁₁, h₁₂, h₁₃⟩ :=
    exists_edge_of_square h₁.left h₁.top h₁.bottom h₁.right
  obtain ⟨w₀, w₁, F₂, hF₂, h₂₀, h₂₁, h₂₂, h₂₃⟩ :=
    exists_edge_of_square h₂.left h₂.top h₂.bottom h₂.right
  obtain rfl : v₁ = w₀ := arrowVertex_ext (h₁₃.symm.trans h₂₀)
  have hedge {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : Edge v w) (i : Fin 2) :
      SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C i =
        SSet.yonedaEquiv.symm (F.map (arrowEndpoint C i)).edge :=
    SSet.yonedaEquiv_symm_comp _ _
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq hac
  obtain ⟨τ, hτ₂, hτ₀, hτ⟩ := exists_triangle_of_innerFibration (arrowEndpoint C 1)
    (f := SSet.yonedaEquiv.symm F₁.edge) (g := SSet.yonedaEquiv.symm F₂.edge)
    (by rw [F₁.δ_zero_yonedaEquiv_symm, F₂.δ_one_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm t.simplex)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂, h₁₂, hedge])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀, h₂₂, hedge])
  have hE : IsCartesianEdge (arrowEndpoint C 1) (stdSimplex.δ 1 ≫ τ) :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) τ
      (by rw [hτ₀]; exact isCartesianEdge_of_square hs₂ hF₂)).1
        (by rw [hτ₂]; exact isCartesianEdge_of_square hs₁ hF₁)
  let G : Edge v₀ w₁ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ τ))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← stdSimplex_δ_one_δ_two,
      Category.assoc, hτ₂, F₁.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    (by
      have h : (stdSimplex.δ 0 ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
          stdSimplex.δ 0 ≫ stdSimplex.δ 0 :=
        CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := 0) le_rfl
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h,
        Category.assoc, hτ₀, F₂.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply])
  have hG : SSet.yonedaEquiv.symm G.edge = stdSimplex.δ 1 ≫ τ := Equiv.symm_apply_apply _ _
  have hs : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm G.edge)) := by
    rw [← isCartesianEdge_arrowTarget_iff_isPullbackSquare, hG]
    exact hE
  have hb : ac'.edge = (G.map (arrowEndpoint C 1)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← hedge, hG, Category.assoc, hτ, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁]
  have hx : (arrowEndpoint C 0).app (op ⦋0⦌) v₀ = x := by
    rw [← xa.src_eq, h₁₀]
    exact (arrowVertexEdge v₀).src_eq.symm
  have hy : (arrowEndpoint C 0).app (op ⦋0⦌) w₁ = b' := by
    rw [← bc'.src_eq, h₂₃]
    exact (arrowVertexEdge w₁).src_eq.symm
  let xb' : Edge x b' := Edge.mk (G.map (arrowEndpoint C 0)).edge
    ((G.map (arrowEndpoint C 0)).src_eq.trans hx) ((G.map (arrowEndpoint C 0)).tgt_eq.trans hy)
  have hxb' : homMk xb' = homMk xb ≫ homMk bb := by
    have hComp : Edge.CompStruct xb bb xb' :=
      Edge.CompStruct.mk (SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0))
        (by
          change C.δ 2 (SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)) = xb.edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hτ₂, hedge, Equiv.apply_symm_apply]
          exact h₁₁.symm)
        (by
          change C.δ 0 (SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)) = bb.edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hτ₀, hedge, Equiv.apply_symm_apply]
          exact h₂₁.symm)
        (by
          change C.δ 1 (SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)) = xb'.edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← hG, hedge, Equiv.apply_symm_apply]
          rfl)
    exact (HomotopyCategory.homMk_comp_homMk hComp).symm
  exact ⟨_, xb', hs, (isSquareWithSides_uncurry_edge G).of_edge_eq h₁₀ rfl hb h₂₃, hxb'⟩

/-- If `f : e ⟶ a` is an effective epimorphism in an ∞-topos `Y` and `e ×_a e ⟶ e × e` is
`(n - 2)`-truncated, then `a` is `(n - 1)`-truncated. -/
private theorem isTruncatedObject_target_of_isEffectiveEpimorphism_of_kernelPair_truncated
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    {n : ℕ} {e a K P t : Y _⦋0⦌} (ht : LeanFormalizations.Quasicategories.IsFinal Y t)
    {f : Edge e a} (hfEff : IsEffectiveEpimorphism f)
    {et : Edge e t} {g : Edge K P} {p₁ p₂ : Edge P e} {k₁ k₂ : Edge K e}
    {sP sK : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y}
    (hsP : IsPullbackSquare sP) (hsPs : IsSquareWithSides sP p₁ p₂ et et)
    (hsK : IsPullbackSquare sK) (hsKs : IsSquareWithSides sK k₁ k₂ f f)
    (hg₁ : homMk g ≫ homMk p₁ = homMk k₁) (hg₂ : homMk g ≫ homMk p₂ = homMk k₂)
    (hgTrunc : IsTruncatedMorphism ((n : ℤ) - 2) g) :
    IsTruncatedObject ((n : ℤ) - 1) a := by
  have hCart : IsCartesianFibration (arrowEndpoint Y 1) :=
    hY.connectivityAmbient.isCartesianFibration
  have hUnivS : HasUniversalColimitsOfShape (simplexCategoryNerve.{u + 1}).op Y := by
    have : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op :=
      small_simplexCategoryNerve_op.{u, u + 1}
    exact hY.hasSmallUniversalColimits_anyUniverse _
  have hColimS : ∀ d : (simplexCategoryNerve.{u + 1}).op ⟶ Y, ∃ c, IsInfinityColimit d c := fun d ↦ by
    have : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op :=
      small_simplexCategoryNerve_op.{u, u + 1}
    obtain ⟨c, hcBase, hc⟩ := hY.admitsSmallColimits d
    exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hcBase⟩,
      (isInfinityColimit_iff_isColimitDiagram d _).2 (by rw [Equiv.apply_symm_apply]; exact hc)⟩
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal t).1
    ((isTruncatedObject_neg_two_iff_isFinal t).2 ht)).isTerminal_homotopyCategory
  obtain ⟨atEdge₀, -⟩ := exists_edge_of_homotopyCategory_hom (hterm.from (HomotopyCategory.mk a))
  let atEdge : Edge a t := Edge.mk atEdge₀.edge atEdge₀.src_eq atEdge₀.tgt_eq
  have hfat : homMk f ≫ homMk atEdge = homMk et := hterm.hom_ext _ _
  -- Step 1: `R = a ×_t e`, projections `c : R ⟶ a`, `r : R ⟶ e`, and section `σ = (f, 1) : e ⟶ R`.
  obtain ⟨R, c, r, s₁, hs₁, hs₁s⟩ := exists_isPullbackSquare_isSquareWithSides hCart atEdge et
  obtain ⟨χ, hχc, hχr⟩ := hs₁.exists_hom hs₁s.left hs₁s.top hs₁s.bottom hs₁s.right (homMk f)
    (𝟙 _) (by rw [hfat, Category.id_comp])
  obtain ⟨σ₀, hσEq⟩ := exists_edge_of_homotopyCategory_hom χ
  let σ : Edge e R := Edge.mk σ₀.edge σ₀.src_eq σ₀.tgt_eq
  have hσEq' : homMk σ = χ := hσEq
  rw [← hσEq'] at hχc hχr
  -- Step 2: `P' = e ×_a R`, projections `π₁ : P' ⟶ e`, `π₂ : P' ⟶ R`.
  obtain ⟨P', π₁, π₂, sA, hsA, hsAs⟩ := exists_isPullbackSquare_isSquareWithSides hCart f c
  have hπ₂Eff : IsEffectiveEpimorphism π₂ :=
    hfEff.baseChange_of_isPullbackSquare hUnivS hColimS ((isPullbackSquare_swap sA).2 hsA)
      hsAs.swapSelfProduct.right.symm hsAs.swapSelfProduct.left.symm
  -- Paste `sA` and `s₁`: `P'` is `e ×_t e` with left `π₁` and top `π₂' = π₂ ≫ r`.
  obtain ⟨sP', π₂', hsP', hsP's, hπ₂'⟩ := exists_paste_with_top hsA hs₁ hsAs hs₁s hfat
  -- Step 3: `K' = e ×_R P'`, projections `κ₁ : K' ⟶ e`, `g' : K' ⟶ P'`.
  obtain ⟨K', κ₁, g', sB, hsB, hsBs⟩ := exists_isPullbackSquare_isSquareWithSides hCart σ π₂
  -- Paste `sB` and `sA^swap`: `K'` is `e ×_a e` with left `κ₁` and top `κ₂ = g' ≫ π₁`.
  obtain ⟨sK', κ₂, hsK', hsK's, hκ₂⟩ := exists_paste_with_top hsB ((isPullbackSquare_swap sA).2 hsA)
    hsBs hsAs.swapSelfProduct hχc
  -- Compare `P ≅ P'` (swapped so left is `π₂'` and top is `π₁`) and `K ≅ K'`.
  obtain ⟨αP, hαP₁, hαP₂⟩ := exists_iso_of_two_pullbackSquares hsP ((isPullbackSquare_swap sP').2 hsP')
    hsPs.left.symm hsPs.top.symm hsPs.bottom.symm hsPs.right.symm
    hsP's.swapSelfProduct.left.symm hsP's.swapSelfProduct.top.symm
    hsP's.swapSelfProduct.bottom.symm hsP's.swapSelfProduct.right.symm
  obtain ⟨αK, hαK₁, hαK₂⟩ := exists_iso_of_two_pullbackSquares hsK hsK'
    hsKs.left.symm hsKs.top.symm hsKs.bottom.symm hsKs.right.symm
    hsK's.left.symm hsK's.top.symm hsK's.bottom.symm hsK's.right.symm
  have hg'π₂' : homMk g' ≫ homMk π₂' = homMk κ₁ := by
    rw [hπ₂', ← Category.assoc]
    have hsqB : homMk κ₁ ≫ homMk σ = homMk g' ≫ homMk π₂ :=
      homMk_comp_eq_of_square hsBs.left hsBs.top hsBs.bottom hsBs.right
    rw [← hsqB, Category.assoc, hχr, Category.comp_id]
  have hgSqComm : homMk g ≫ αP.hom = αK.hom ≫ homMk g' := by
    refine pullbackOverFinal_hom_ext ht ((isPullbackSquare_swap sP').2 hsP') hsP's.swapSelfProduct
      ?_ ?_
    · rw [Category.assoc, ← hαP₁, hg₁, hαK₁, Category.assoc, hg'π₂']
    · rw [Category.assoc, ← hαP₂, hg₂, hαK₂, Category.assoc, hκ₂]
  -- Step 4: Descend `(n - 2)`-truncatedness from `g'` to `σ` along `π₂`.
  have hg'Trunc : IsTruncatedMorphism ((n : ℤ) - 2) g' :=
    (isTruncatedMorphism_iff_of_commSq αK αP hgSqComm ((n : ℤ) - 2)).1 hgTrunc
  have hσTrunc : IsTruncatedMorphism ((n : ℤ) - 2) σ :=
    (isTruncatedMorphism_iff_of_pullbackSquare_effectiveEpimorphism hUnivS hColimS
      ((isPullbackSquare_swap sB).2 hsB)
      hsBs.swapSelfProduct.left.symm hsBs.swapSelfProduct.top.symm
      hsBs.swapSelfProduct.bottom.symm hsBs.swapSelfProduct.right.symm hπ₂Eff ((n : ℤ) - 2)).2 hg'Trunc
  -- Step 5: Construct `D = a ×_t a` via `SelfProductSquares`, diagonal `δ`, and descend `σ` to `δ`.
  let : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let πt := simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Y)
  obtain ⟨D0, d0₁, d0₂, sD0, hsD0, hsD0s⟩ := exists_isPullbackSquare_isSquareWithSides hCart atEdge atEdge
  obtain ⟨q, -, -, hlim, hq, -, -, -, -⟩ := hsD0.exists_isLimitDiagram_pair hsD0s
  have hq' : simplicialJoinInr _ _ ≫ q = SSet.const (overcategoryVertex atEdge) := by
    rw [hq]; apply coprod.hom_ext <;> simp
  obtain ⟨κ, hκ⟩ := hlim.exists_isConstantConeMorphism hq'
  obtain ⟨q₁, q₂, sD, hsD, hsDsRaw, hδ₁, hδ₂⟩ := hκ.exists_isPullbackSquare_diagonal hlim hq'
  have haEq : πt.app (op ⦋0⦌) (overcategoryVertex atEdge) = a :=
    simplicialOvercategoryProjection_overcategoryVertex atEdge
  let D := πt.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q))
  let d₁ : Edge D a := Edge.mk q₁.edge q₁.src_eq (q₁.tgt_eq.trans haEq)
  let d₂ : Edge D a := Edge.mk q₂.edge q₂.src_eq (q₂.tgt_eq.trans haEq)
  let δ : Edge a D := Edge.mk (hκ.apexEdge.map πt).edge
    ((hκ.apexEdge.map πt).src_eq.trans haEq) (hκ.apexEdge.map πt).tgt_eq
  have hOverEdge : (overVertexEdgeStruct t (overcategoryVertex atEdge)).edge = atEdge.edge :=
    overVertexEdgeStruct_overcategoryVertex atEdge
  have hsDs : IsSquareWithSides sD d₁ d₂ atEdge atEdge :=
    hsDsRaw.of_edge_eq rfl rfl hOverEdge.symm hOverEdge.symm
  have hCompId : ∀ {x x' y : Y _⦋0⦌} (hx : x = x') (u : Edge x y) (u' : Edge x' y)
      (v : Edge y x) (v' : Edge y x'), u.edge = u'.edge → v.edge = v'.edge →
      homMk u ≫ homMk v = 𝟙 (HomotopyCategory.mk x) →
      homMk u' ≫ homMk v' = 𝟙 (HomotopyCategory.mk x') := by
    rintro x _ y rfl u u' v v' hu hv h
    rwa [← Edge.ext hu, ← Edge.ext hv]
  have hδ₁' : homMk δ ≫ homMk d₁ = 𝟙 (HomotopyCategory.mk a) :=
    hCompId haEq (hκ.apexEdge.map πt) δ q₁ d₁ rfl rfl hδ₁
  have hδ₂' : homMk δ ≫ homMk d₂ = 𝟙 (HomotopyCategory.mk a) :=
    hCompId haEq (hκ.apexEdge.map πt) δ q₂ d₂ rfl rfl hδ₂
  obtain ⟨R', r', iD, sRD, hsRD, hsRDs⟩ := exists_isPullbackSquare_isSquareWithSides hCart f d₂
  have hiDEff : IsEffectiveEpimorphism iD :=
    hfEff.baseChange_of_isPullbackSquare hUnivS hColimS ((isPullbackSquare_swap sRD).2 hsRD)
      hsRDs.swapSelfProduct.right.symm hsRDs.swapSelfProduct.left.symm
  obtain ⟨sR', c', hsR', hsR's, hc'⟩ :=
    exists_paste_with_top hsRD ((isPullbackSquare_swap sD).2 hsD) hsRDs hsDs.swapSelfProduct hfat
  obtain ⟨αR, hαRc, hαRr⟩ := exists_iso_of_two_pullbackSquares hs₁ ((isPullbackSquare_swap sR').2 hsR')
    hs₁s.left.symm hs₁s.top.symm hs₁s.bottom.symm hs₁s.right.symm
    hsR's.swapSelfProduct.left.symm hsR's.swapSelfProduct.top.symm
    hsR's.swapSelfProduct.bottom.symm hsR's.swapSelfProduct.right.symm
  obtain ⟨E', j', σ', sC, hsC, hsCs⟩ := exists_isPullbackSquare_isSquareWithSides hCart δ iD
  obtain ⟨sE', e', hsE', hsE's, he'⟩ := exists_paste_with_top hsC ((isPullbackSquare_swap sRD).2 hsRD)
    hsCs hsRDs.swapSelfProduct (hδ₂'.trans (HomotopyCategory.homMk_id a).symm)
  have he'Iso : IsIso (homMk e') := by
    have hId : IsTruncatedMorphism (-2) (Edge.id a) :=
      (isTruncatedMorphism_neg_two_iff_isIso _).2 (by rw [HomotopyCategory.homMk_id]; infer_instance)
    exact (isTruncatedMorphism_neg_two_iff_isIso e').1
      (isTruncatedMorphism_of_pullbackSquare ((isPullbackSquare_swap sE').2 hsE')
        hsE's.swapSelfProduct.left.symm hsE's.swapSelfProduct.right.symm hId)
  have hσSqComm : homMk σ ≫ αR.hom = (asIso (homMk e')).inv ≫ homMk σ' := by
    rw [Iso.eq_inv_comp]
    refine pullbackOverFinal_hom_ext ht ((isPullbackSquare_swap sR').2 hsR') hsR's.swapSelfProduct
      ?_ ?_
    · rw [Category.assoc, Category.assoc, ← hαRc, hχc]
      have hsqC : homMk j' ≫ homMk δ = homMk σ' ≫ homMk iD :=
        homMk_comp_eq_of_square hsCs.left hsCs.top hsCs.bottom hsCs.right
      have hsqE' : homMk j' ≫ homMk (Edge.id a) = homMk e' ≫ homMk f :=
        homMk_comp_eq_of_square hsE's.left hsE's.top hsE's.bottom hsE's.right
      rw [HomotopyCategory.homMk_id, Category.comp_id] at hsqE'
      change homMk e' ≫ homMk f = homMk σ' ≫ homMk c'
      rw [hc', ← Category.assoc, ← hsqC, Category.assoc, hδ₁', Category.comp_id, hsqE']
    · rw [Category.assoc, Category.assoc, ← hαRr, hχr, Category.comp_id]
      exact he'
  have hσ'Trunc : IsTruncatedMorphism ((n : ℤ) - 2) σ' :=
    (isTruncatedMorphism_iff_of_commSq (asIso (homMk e')).symm αR hσSqComm ((n : ℤ) - 2)).1 hσTrunc
  have hδTrunc : IsTruncatedMorphism ((n : ℤ) - 2) δ :=
    (isTruncatedMorphism_iff_of_pullbackSquare_effectiveEpimorphism hUnivS hColimS
      ((isPullbackSquare_swap sC).2 hsC)
      hsCs.swapSelfProduct.left.symm hsCs.swapSelfProduct.top.symm
      hsCs.swapSelfProduct.bottom.symm hsCs.swapSelfProduct.right.symm hiDEff ((n : ℤ) - 2)).2 hσ'Trunc
  -- Step 6: Deduce `IsTruncatedMorphism ((n : ℤ) - 1) atEdge` via `SelfProductSquares` (HTT 5.5.6.15).
  have hδ₀Trunc : IsTruncatedMorphism ((n : ℤ) - 2) (hκ.apexEdge.map πt) :=
    (isTruncatedMorphism_iff_of_edge_eq (f := hκ.apexEdge.map πt) (f' := δ) rfl).2 hδTrunc
  have hObj : IsTruncatedObject ((n : ℤ) - 1) (overcategoryVertex atEdge) := by
    have h1 : IsTruncatedMorphism ((n : ℤ) - 1 - 1) hκ.apexEdge := by
      have h2 : (n : ℤ) - 1 - 1 = (n : ℤ) - 2 := by omega
      rw [h2]
      exact ((isRightFibration_simplicialOvercategoryProjection
        (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Y)).isTruncatedMorphism_map_iff
          ((n : ℤ) - 2) hκ.apexEdge).2 hδ₀Trunc
    exact (hκ.isTruncatedObject_iff_apexEdge hlim (by omega)).2 h1
  have hatTrunc : IsTruncatedMorphism ((n : ℤ) - 1) atEdge :=
    (isTruncatedMorphism_iff_isTruncatedObject_overcategory ((n : ℤ) - 1) atEdge).2 hObj
  have htTrunc : IsTruncatedObject ((n : ℤ) - 1) t :=
    ((isTruncatedObject_neg_two_iff_isFinal t).2 ht).mono (by omega)
  exact (isTruncatedObject_source_iff_isTruncatedMorphism htTrunc atEdge).2 hatTrunc

/-! ### Geometric side identifications for `faceSquareShapeIso` and `groupoidPairConeIndex` -/

private theorem horn22_ι₀₂_comp_horn22LeftConeIsoSquare_local :
    SSet.horn₂₂.ι₀₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
      horn22LeftConeIsoSquare.hom =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) := by
  apply (cancel_mono squareIsoNerve.{u}.hom).1
  rw [Category.assoc, Category.assoc, simplicialJoinInr_horn22LeftConeIsoSquare]
  apply nerve_poset_hom_ext
  intro x
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases i <;> rfl

private theorem horn22_ι₁₂_comp_horn22LeftConeIsoSquare_local :
    SSet.horn₂₂.ι₁₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
      horn22LeftConeIsoSquare.hom =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
  apply (cancel_mono squareIsoNerve.{u}.hom).1
  rw [Category.assoc, Category.assoc, simplicialJoinInr_horn22LeftConeIsoSquare]
  apply nerve_poset_hom_ext
  intro x
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases i <;> rfl

private theorem faceSquareShapeIso_inv_left :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
      faceSquareShapeIso.{u}.inv =
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        SSet.const (ComposableArrows.mk₀
          (AsSmall.up.obj WalkingCospan.left : SimplicialObjectRestriction.FaceCospan.{u}))) := by
  rw [Iso.comp_inv_eq]
  apply (cancel_mono squareIsoNerve.{u}.hom).1
  apply nerve_poset_hom_ext
  intro x
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases i
  · have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (simplicialJoinStdIso.{u} 0 0).inv = simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
          squareIsoNerve.{u}.hom) =
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        ((simplicialJoinStdIso.{u} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
            SSet.const (ComposableArrows.mk₀
              (AsSmall.up.obj WalkingCospan.left : SimplicialObjectRestriction.FaceCospan.{u}))) ≫
          faceSquareShapeIso.{u}.hom ≫ squareIsoNerve.{u}.hom) := by
      rw [← Category.assoc _ (simplicialJoinStdIso 0 0).inv, h1]
      dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
      rw [Iso.prod_hom, Iso.refl_hom, ← Category.assoc (simplicialJoinInl _ _),
        simplicialJoinInl_naturality, Category.id_comp, ← Category.assoc (simplicialJoinInl _ _),
        ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.id_comp,
        Category.assoc, simplicialJoinInl_horn22LeftConeIsoSquare]
      apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
    have h3 := congrArg SSet.yonedaEquiv h2
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const] at h3
  · have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (simplicialJoinStdIso.{u} 0 0).inv = simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
          squareIsoNerve.{u}.hom) =
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        ((simplicialJoinStdIso.{u} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
            SSet.const (ComposableArrows.mk₀
              (AsSmall.up.obj WalkingCospan.left) :
              (nerve SimplicialObjectRestriction.FaceCospan.{u}) _⦋0⦌)) ≫
          faceSquareShapeIso.{u}.hom ≫ squareIsoNerve.{u}.hom) := by
      rw [← Category.assoc _ (simplicialJoinStdIso 0 0).inv, h1]
      dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
      rw [Iso.prod_hom, Iso.refl_hom, ← Category.assoc (simplicialJoinInr _ _),
        simplicialJoinInr_naturality, Category.assoc,
        ← Category.assoc (simplicialJoinInr _ _), ← Category.assoc (simplicialJoinInr _ _),
        simplicialJoinInr_naturality, Category.assoc, Category.assoc,
        simplicialJoinInr_horn22LeftConeIsoSquare]
      dsimp only [nerveFaceCospanIsoHorn, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, Iso.inv_hom_id_assoc]
      apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
    have h3 := congrArg SSet.yonedaEquiv h2
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const] at h3

private theorem faceSquareShapeIso_inv_top :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
      faceSquareShapeIso.{u}.inv =
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        SSet.const (ComposableArrows.mk₀
          (AsSmall.up.obj WalkingCospan.right : SimplicialObjectRestriction.FaceCospan.{u}))) := by
  rw [Iso.comp_inv_eq]
  apply (cancel_mono squareIsoNerve.{u}.hom).1
  apply nerve_poset_hom_ext
  intro x
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases i
  · have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (simplicialJoinStdIso.{u} 0 0).inv = simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
          squareIsoNerve.{u}.hom) =
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        ((simplicialJoinStdIso.{u} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
            SSet.const (ComposableArrows.mk₀
              (AsSmall.up.obj WalkingCospan.right : SimplicialObjectRestriction.FaceCospan.{u}))) ≫
          faceSquareShapeIso.{u}.hom ≫ squareIsoNerve.{u}.hom) := by
      rw [← Category.assoc _ (simplicialJoinStdIso 0 0).inv, h1]
      dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
      rw [Iso.prod_hom, Iso.refl_hom, ← Category.assoc (simplicialJoinInl _ _),
        simplicialJoinInl_naturality, Category.id_comp, ← Category.assoc (simplicialJoinInl _ _),
        ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.id_comp,
        Category.assoc, simplicialJoinInl_horn22LeftConeIsoSquare]
      apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
    have h3 := congrArg SSet.yonedaEquiv h2
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const] at h3
  · have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (simplicialJoinStdIso.{u} 0 0).inv = simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
          squareIsoNerve.{u}.hom) =
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        ((simplicialJoinStdIso.{u} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
            SSet.const (ComposableArrows.mk₀
              (AsSmall.up.obj WalkingCospan.right) :
              (nerve SimplicialObjectRestriction.FaceCospan.{u}) _⦋0⦌)) ≫
          faceSquareShapeIso.{u}.hom ≫ squareIsoNerve.{u}.hom) := by
      rw [← Category.assoc _ (simplicialJoinStdIso 0 0).inv, h1]
      dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
      rw [Iso.prod_hom, Iso.refl_hom, ← Category.assoc (simplicialJoinInr _ _),
        simplicialJoinInr_naturality, Category.assoc,
        ← Category.assoc (simplicialJoinInr _ _), ← Category.assoc (simplicialJoinInr _ _),
        simplicialJoinInr_naturality, Category.assoc, Category.assoc,
        simplicialJoinInr_horn22LeftConeIsoSquare]
      dsimp only [nerveFaceCospanIsoHorn, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, Iso.inv_hom_id_assoc]
      apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
    have h3 := congrArg SSet.yonedaEquiv h2
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const] at h3

private theorem faceSquareShapeIso_inv_bot_aug :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
      faceSquareShapeIso.{u}.inv ≫ augmentationPullbackSquareIndex.{u} =
    augmentationEdgeMap.{u} := by
  have h1 : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
        faceSquareShapeIso.{u}.inv =
      SSet.horn₂₂.ι₁₂ ≫ nerveFaceCospanIsoHorn.{u}.inv ≫
        simplicialJoinInr (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) := by
    rw [Iso.comp_inv_eq]
    dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
    simp only [Iso.prod_hom, Iso.refl_hom, Category.assoc]
    rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
      Category.assoc, ← Category.assoc nerveFaceCospanIsoHorn.inv, Iso.inv_hom_id,
      Category.id_comp, horn22_ι₁₂_comp_horn22LeftConeIsoSquare_local]
  rw [← Category.assoc, h1, Category.assoc, Category.assoc, augmentationPullbackSquareIndex_inr]
  apply SSet.yonedaEquiv.injective
  apply ComposableArrows.ext₁ <;> rfl

private theorem faceSquareShapeIso_inv_right_aug :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
      faceSquareShapeIso.{u}.inv ≫ augmentationPullbackSquareIndex.{u} =
    augmentationEdgeMap.{u} := by
  have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
        faceSquareShapeIso.{u}.inv =
      SSet.horn₂₂.ι₀₂ ≫ nerveFaceCospanIsoHorn.{u}.inv ≫
        simplicialJoinInr (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) := by
    rw [Iso.comp_inv_eq]
    dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
    simp only [Iso.prod_hom, Iso.refl_hom, Category.assoc]
    rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
      Category.assoc, ← Category.assoc nerveFaceCospanIsoHorn.inv, Iso.inv_hom_id,
      Category.id_comp, horn22_ι₀₂_comp_horn22LeftConeIsoSquare_local]
  rw [← Category.assoc, h1, Category.assoc, Category.assoc, augmentationPullbackSquareIndex_inr]
  apply SSet.yonedaEquiv.injective
  apply ComposableArrows.ext₁ <;> rfl

private theorem groupoidPairConeIndex_edge_aug (b : Bool) :
    (simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        SSet.const (ULift.up b : endpointPair.{u} _⦋0⦌)) ≫
      groupoidPairConeIndex.{u} ≫ simplicialObjectAugmentationInclusion.{u} =
    SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁
        (AsSmall.up.map (WithInitial.incl.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ (if b then 1 else 0)))).op :
        augmentedSimplicialObjectIndex.{u} _⦋1⦌) := by
  dsimp only [groupoidPairConeIndex, simplicialObjectAugmentationInclusion]
  simp only [Category.assoc]
  rw [Iso.hom_inv_id_assoc]
  have hMap : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (SSet.const (ULift.up b : endpointPair.{u} _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ endpointPair.{u})) ≫
      simplicialJoinBifunctor.map
        ((stdSimplex.isoNerve.{u} 0).hom ×ₘ endpointPairIsoDiscreteNerve.{u}.hom) =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (SSet.const (ComposableArrows.mk₀ (Discrete.mk (ULift.up b)) :
          (nerve PairBaseCat.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ nerve PairBaseCat.{u})) ≫
      simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 _) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
  rw [← Category.assoc (simplicialJoinBifunctor.map _), hMap, Category.assoc]
  have hPre := congrArg (· ≫ nerveMap pairConeToSimplexOp.{u} ≫
      nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op)
    (leftConeNerveIso_edge (C := PairBaseCat.{u}) (Discrete.mk (ULift.up b)))
  dsimp only [leftConeNerveIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.prod_hom,
    Iso.refl_hom] at hPre
  simp only [Category.assoc] at hPre
  refine hPre.trans ?_
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change (nerveMap pairConeToSimplexOp.{u} ≫
      nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op).app (op ⦋1⦌)
      (SSet.yonedaEquiv (SSet.yonedaEquiv.symm
        (ComposableArrows.mk₁ (Join.edge (C := PointCat.{u}) (D := PairBaseCat.{u})
          (ULift.up (0 : Fin 1)) (Discrete.mk (ULift.up b)))))) =
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ (AsSmall.up.map (WithInitial.incl.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ (if b then 1 else 0)))).op :
        augmentedSimplicialObjectIndex.{u} _⦋1⦌))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine CategoryTheory.Functor.ext (fun i ↦ by fin_cases i <;> rfl) (fun {x y} f ↦ ?_)
  fin_cases x <;> fin_cases y
  · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
  · have hf : f = homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim _ _; subst hf
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    apply Quiver.Hom.unop_inj
    apply congrArg AsSmall.up.map
    apply congrArg WithInitial.incl.map
    cases b <;> (apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl)
  · exact absurd (leOfHom f) (by decide)
  · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp

private theorem limitConeLeg_map_edge {K C D : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) (F : C ⟶ D) (k : K _⦋0⦌) :
    ((limitConeLeg q k).map F).edge = (limitConeLeg (q ≫ F) k).edge := by
  rw [Edge.map_edge, limitConeLeg_edge, limitConeLeg_edge, ← SSet.yonedaEquiv_comp,
    Category.assoc, Category.assoc]

/-- Helper: lifting a matching edge `g : Q₁ ⟶ P` in `Y` to `τ≤n-1 Y` and transferring
`(n - 2)`-truncatedness from `IsNEfficientGroupoid n Q`. -/
private theorem isTruncatedMorphism_matching_of_isNEfficientGroupoid
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) (n : ℕ)
    (Q : SimplicialObjectIn (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}))
    (hQ : let : (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _; IsNEfficientGroupoid n Q)
    (qX : simplicialLeftCone endpointPair.{u + 1} ⟶ (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}))
    (hqXBase : simplicialJoinInr (Δ[0] : SSet.{u + 1}) endpointPair.{u + 1} ≫ qX =
      SSet.const (SSet.yonedaEquiv (Q.degree 0)))
    (hqXLim : IsLimitDiagram qX)
    {K P e : Y _⦋0⦌} {p₁ p₂ : Edge P e} {k₁ k₂ : Edge K e} {g : Edge K P}
    (hKVal : (truncatedObjects ((n : ℤ) - 1) Y).ι.app (op ⦋0⦌) (SSet.yonedaEquiv (Q.degree 1)) = K)
    (hPVal : (truncatedObjects ((n : ℤ) - 1) Y).ι.app (op ⦋0⦌) (limitConeApex qX) = P)
    (hLegF : ((limitConeLeg qX (ULift.up false : endpointPair.{u + 1} _⦋0⦌)).map
      (truncatedObjects ((n : ℤ) - 1) Y).ι).edge = p₁.edge)
    (hLegT : ((limitConeLeg qX (ULift.up true : endpointPair.{u + 1} _⦋0⦌)).map
      (truncatedObjects ((n : ℤ) - 1) Y).ι).edge = p₂.edge)
    (hPairF : ((limitConeLeg (groupoidPairCone Q) (ULift.up false : endpointPair.{u + 1} _⦋0⦌)).map
      (truncatedObjects ((n : ℤ) - 1) Y).ι).edge = k₁.edge)
    (hPairT : ((limitConeLeg (groupoidPairCone Q) (ULift.up true : endpointPair.{u + 1} _⦋0⦌)).map
      (truncatedObjects ((n : ℤ) - 1) Y).ι).edge = k₂.edge)
    (hg₁ : homMk g ≫ homMk p₁ = homMk k₁) (hg₂ : homMk g ≫ homMk p₂ = homMk k₂) :
    IsTruncatedMorphism ((n : ℤ) - 2) g := by
  let X := (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1})
  let ι := (truncatedObjects ((n : ℤ) - 1) Y).ι
  let : X.Quasicategory := fullSubcategory_quasicategory _
  have hYfin : AdmitsFiniteColimits Y.op := hY.admitsFiniteColimits_op
  have hXfin : AdmitsFiniteColimits X.op := admitsFiniteColimits_op_truncatedObjects hYfin ((n : ℤ) - 1)
  have hιLex : IsLeftExact ι := isLeftExact_truncatedObjects_ι hYfin ((n : ℤ) - 1)
  have hgRange : Subcomplex.range (SSet.yonedaEquiv.symm g.edge) ≤
      truncatedObjects ((n : ℤ) - 1) Y := by
    refine range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · dsimp only
      have hv : (SSet.yonedaEquiv.symm g.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = K := by
        have h := g.δ_one_yonedaEquiv_symm
        rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
        have h' := congrArg SSet.yonedaEquiv h
        rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
      change IsTruncatedObject ((n : ℤ) - 1)
        ((SSet.yonedaEquiv.symm g.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      rw [hv, ← hKVal]; exact isTruncatedObject_val _
    · dsimp only
      have hv : (SSet.yonedaEquiv.symm g.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = P := by
        have h := g.δ_zero_yonedaEquiv_symm
        rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
        have h' := congrArg SSet.yonedaEquiv h
        rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
      change IsTruncatedObject ((n : ℤ) - 1)
        ((SSet.yonedaEquiv.symm g.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
      rw [hv, ← hPVal]; exact isTruncatedObject_val _
  let gXMap : (Δ[1] : SSet.{u + 1}) ⟶ X := Subcomplex.lift (SSet.yonedaEquiv.symm g.edge) hgRange
  have hgXι : gXMap ≫ ι = SSet.yonedaEquiv.symm g.edge := Subcomplex.lift_ι _ hgRange
  let gX : Edge (SSet.yonedaEquiv (Q.degree 1)) (limitConeApex qX) :=
    Edge.mk (SSet.yonedaEquiv gXMap)
      (by
        apply Subtype.ext
        change ι.app (op ⦋0⦌) (X.map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv gXMap)) =
          ι.app (op ⦋0⦌) _
        rw [NatTrans.naturality_apply, ← SSet.yonedaEquiv_comp, hgXι, Equiv.apply_symm_apply]
        exact g.src_eq.trans hKVal.symm)
      (by
        apply Subtype.ext
        change ι.app (op ⦋0⦌) (X.map (SimplexCategory.δ (0 : Fin 2)).op (SSet.yonedaEquiv gXMap)) =
          ι.app (op ⦋0⦌) _
        rw [NatTrans.naturality_apply, ← SSet.yonedaEquiv_comp, hgXι, Equiv.apply_symm_apply]
        exact g.tgt_eq.trans hPVal.symm)
  have hgXMapEdge : (gX.map ι).edge = g.edge := by
    rw [Edge.map_edge]
    change ι.app (op ⦋1⦌) (SSet.yonedaEquiv gXMap) = g.edge
    rw [← SSet.yonedaEquiv_comp, hgXι, Equiv.apply_symm_apply]
  obtain ⟨ffι⟩ := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty ((n : ℤ) - 1) Y)).ordinary
  have hιFaithful : (mapHomotopyCategory ι).Faithful := ffι.faithful
  have hgXTrunc : IsTruncatedMorphism ((n : ℤ) - 2) gX := by
    refine ((isNEfficientGroupoid_iff_isTruncatedMorphism_of_homotopyFactors n Q qX hqXBase
      hqXLim gX ?_).1 hQ).2
    intro b
    apply (mapHomotopyCategory ι).map_injective
    simp only [Functor.map_comp, mapHomotopyCategory_map_homMk, eqToHom_map]
    have hEdgeEq : ∀ {x₁ x₂ y₁ y₂ : Y _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
        (u₁ : Edge x₁ y₁) (u₂ : Edge x₂ y₂), u₁.edge = u₂.edge →
        homMk u₁ = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk u₂ ≫
          eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
      rintro x₁ _ y₁ _ rfl rfl u₁ u₂ hu; simp [Edge.ext hu]
    cases b with
    | false =>
      rw [hEdgeEq hKVal hPVal (gX.map ι) g hgXMapEdge,
        hEdgeEq hPVal
          (((limitConeLeg qX _).map ι).tgt_eq.symm.trans ((congrArg (Y.δ 0) hLegF).trans p₁.tgt_eq))
          ((limitConeLeg qX _).map ι) p₁ hLegF,
        hEdgeEq
          (((limitConeLeg (groupoidPairCone Q) _).map ι).src_eq.symm.trans
            ((congrArg (Y.δ 1) hPairF).trans k₁.src_eq))
          (((limitConeLeg (groupoidPairCone Q) _).map ι).tgt_eq.symm.trans
            ((congrArg (Y.δ 0) hPairF).trans k₁.tgt_eq))
          ((limitConeLeg (groupoidPairCone Q) _).map ι) k₁ hPairF]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (homMk g), hg₁]
      simp only [eqToHom_trans]
    | true =>
      rw [hEdgeEq hKVal hPVal (gX.map ι) g hgXMapEdge,
        hEdgeEq hPVal
          (((limitConeLeg qX _).map ι).tgt_eq.symm.trans ((congrArg (Y.δ 0) hLegT).trans p₂.tgt_eq))
          ((limitConeLeg qX _).map ι) p₂ hLegT,
        hEdgeEq
          (((limitConeLeg (groupoidPairCone Q) _).map ι).src_eq.symm.trans
            ((congrArg (Y.δ 1) hPairT).trans k₂.src_eq))
          (((limitConeLeg (groupoidPairCone Q) _).map ι).tgt_eq.symm.trans
            ((congrArg (Y.δ 0) hPairT).trans k₂.tgt_eq))
          ((limitConeLeg (groupoidPairCone Q) _).map ι) k₂ hPairT]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (homMk g), hg₂]
      simp only [eqToHom_trans]
  exact (isTruncatedMorphism_iff_of_edge_eq hgXMapEdge).1
    (hιLex.isTruncatedMorphism_map
      (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hXfin K p)
      ((n : ℤ) - 2) gX hgXTrunc)

/-- Helper: extract the pullback square `V₁ = e ×_a e` with sides `(k₁, k₂, f, f)` from a
Čech nerve `V`. -/
private theorem exists_cechPullbackSquare_of_isCechNerve
    {Y : SSet.{u + 1}} [Y.Quasicategory]
    (V : AugmentedSimplicialObjectIn Y) (hVcech : IsCechNerve V)
    {QY : SimplicialObjectIn Y} (hVforget : V.forget = QY)
    {e a : Y _⦋0⦌} (he : e = SSet.yonedaEquiv (QY.degree 0))
    (f : Edge e a) (hfEdge : f.edge = V.app (op ⦋1⦌) augmentationEdge) :
    let K : Y _⦋0⦌ := SSet.yonedaEquiv (QY.degree 1)
    ∃ (k₁ k₂ : Edge K e) (σV : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y),
      IsPullbackSquare σV ∧ IsSquareWithSides σV k₁ k₂ f f ∧
      k₁.edge = (limitConeLeg (groupoidPairCone QY) (ULift.up false : endpointPair.{u + 1} _⦋0⦌)).edge ∧
      k₂.edge = (limitConeLeg (groupoidPairCone QY) (ULift.up true : endpointPair.{u + 1} _⦋0⦌)).edge := by
  subst he
  have hConstApp : ∀ {K : SSet.{u + 1}} (x : Y _⦋0⦌) (v : K _⦋0⦌),
      (SSet.const x : K ⟶ Y).app (op ⦋0⦌) v = x := fun x v ↦ by
    have h := congrArg SSet.yonedaEquiv (SSet.comp_const (SSet.yonedaEquiv.symm v) x)
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h
  let σV : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y :=
    faceSquareShapeIso.inv ≫ augmentationPullbackSquare V
  have hsK : IsPullbackSquare σV :=
    (isLimitDiagram_iff_isPullbackSquare _).1 ((isCechNerve_iff V).1 hVcech).2
  let K : Y _⦋0⦌ := SSet.yonedaEquiv (QY.degree 1)
  have hPairApex : limitConeApex (groupoidPairCone QY) = K :=
    congrArg SSet.yonedaEquiv (groupoidPairCone_inl QY)
  have hPairBase (b : Bool) :
      (simplicialJoinInr (Δ[0] : SSet.{u + 1}) endpointPair.{u + 1} ≫ groupoidPairCone QY).app
        (op ⦋0⦌) (ULift.up b : endpointPair.{u + 1} _⦋0⦌) = SSet.yonedaEquiv (QY.degree 0) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (groupoidPairCone_inr QY) (op ⦋0⦌))
      (ULift.up b : endpointPair.{u + 1} _⦋0⦌)).trans (hConstApp _ _)
  let k₁ : Edge K (SSet.yonedaEquiv (QY.degree 0)) := Edge.mk
    (limitConeLeg (groupoidPairCone QY) (ULift.up false : endpointPair.{u + 1} _⦋0⦌)).edge
    ((limitConeLeg (groupoidPairCone QY) _).src_eq.trans hPairApex)
    ((limitConeLeg (groupoidPairCone QY) _).tgt_eq.trans (hPairBase false))
  let k₂ : Edge K (SSet.yonedaEquiv (QY.degree 0)) := Edge.mk
    (limitConeLeg (groupoidPairCone QY) (ULift.up true : endpointPair.{u + 1} _⦋0⦌)).edge
    ((limitConeLeg (groupoidPairCone QY) _).src_eq.trans hPairApex)
    ((limitConeLeg (groupoidPairCone QY) _).tgt_eq.trans (hPairBase true))
  have hSideEdge {side : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1]}
      {idx : (Δ[1] : SSet.{u + 1}) ⟶ augmentedSimplicialObjectIndex.{u + 1}}
      (hidx : side ≫ faceSquareShapeIso.inv ≫ augmentationPullbackSquareIndex = idx) :
      side ≫ σV = idx ≫ V := by
    dsimp only [σV, augmentationPullbackSquare]
    rw [← Category.assoc, ← Category.assoc, Category.assoc side, hidx]
  have hk₁Side : SSet.yonedaEquiv.symm k₁.edge =
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ σV := by
    have hAugF := groupoidPairConeIndex_edge_aug.{u + 1} false
    simp only [Bool.false_eq_true, ↓reduceIte] at hAugF
    rw [hSideEdge (by rw [← Category.assoc, faceSquareShapeIso_inv_left, Category.assoc,
        augmentationPullbackSquareIndex_edge_left]), ← hAugF]
    change SSet.yonedaEquiv.symm
      (limitConeLeg (groupoidPairCone QY) (ULift.up false : endpointPair.{u + 1} _⦋0⦌)).edge = _
    rw [limitConeLeg_edge, Equiv.symm_apply_apply, groupoidPairCone, ← hVforget,
      AugmentedSimplicialObjectIn.forget_eq]
    simp only [Category.assoc]
  have hk₂Side : SSet.yonedaEquiv.symm k₂.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ σV := by
    have hAugT := groupoidPairConeIndex_edge_aug.{u + 1} true
    simp only [↓reduceIte] at hAugT
    rw [hSideEdge (by rw [← Category.assoc, faceSquareShapeIso_inv_top, Category.assoc,
        augmentationPullbackSquareIndex_edge_right]), ← hAugT]
    change SSet.yonedaEquiv.symm
      (limitConeLeg (groupoidPairCone QY) (ULift.up true : endpointPair.{u + 1} _⦋0⦌)).edge = _
    rw [limitConeLeg_edge, Equiv.symm_apply_apply, groupoidPairCone, ← hVforget,
      AugmentedSimplicialObjectIn.forget_eq]
    simp only [Category.assoc]
  have hfBotSide : SSet.yonedaEquiv.symm f.edge =
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ σV := by
    rw [hSideEdge faceSquareShapeIso_inv_bot_aug]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hfEdge]
  have hfRightSide : SSet.yonedaEquiv.symm f.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ σV := by
    rw [hSideEdge faceSquareShapeIso_inv_right_aug]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hfEdge]
  exact ⟨k₁, k₂, σV, hsK, ⟨hk₁Side, hk₂Side, hfRightSide, hfBotSide⟩, rfl, rfl⟩

/-- Helper: from a self-product pullback square `sP` of `e → t` over a final object `t`,
lift the induced binary product cone of `(e, e)` into `τ≤n-1 Y`. -/
private theorem exists_lifted_productCone_truncatedObjects
    {Y : SSet.{u + 1}} [Y.Quasicategory] (n : ℕ)
    {t e P : Y _⦋0⦌} (ht : LeanFormalizations.Quasicategories.IsFinal Y t)
    {eX : (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}) _⦋0⦌}
    (heVal : e = (truncatedObjects ((n : ℤ) - 1) Y).ι.app (op ⦋0⦌) eX)
    {et : Edge e t} {p₁ p₂ : Edge P e} {sP : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y}
    (hsP : IsPullbackSquare sP) (hsPs : IsSquareWithSides sP p₁ p₂ et et) :
    ∃ qX : simplicialLeftCone endpointPair.{u + 1} ⟶ (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}),
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) endpointPair.{u + 1} ≫ qX = SSet.const eX ∧
      IsLimitDiagram qX ∧
      (truncatedObjects ((n : ℤ) - 1) Y).ι.app (op ⦋0⦌) (limitConeApex qX) = P ∧
      ((limitConeLeg qX (ULift.up false : endpointPair.{u + 1} _⦋0⦌)).map
        (truncatedObjects ((n : ℤ) - 1) Y).ι).edge = p₁.edge ∧
      ((limitConeLeg qX (ULift.up true : endpointPair.{u + 1} _⦋0⦌)).map
        (truncatedObjects ((n : ℤ) - 1) Y).ι).edge = p₂.edge := by
  let X := (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1})
  let ι := (truncatedObjects ((n : ℤ) - 1) Y).ι
  let πt := simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Y)
  let : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hπtCat : categoricalEquivalences πt :=
    categoricalEquivalences_of_trivialKanFibrations
      ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht)
  obtain ⟨qOver, ev₁, ev₂, hqOverLim, hqOverBase, hev₁, hev₂, hπev₁, hπev₂⟩ :=
    hsP.exists_isLimitDiagram_pair hsPs
  let qTwo : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ Y := qOver ≫ πt
  have hqTwoLim : IsLimitDiagram qTwo :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences hπtCat qOver).2 hqOverLim
  let qY : simplicialLeftCone endpointPair.{u + 1} ⟶ Y :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ endpointPairIsoTwoPoints.hom) ≫ qTwo
  have hqYLim : IsLimitDiagram qY :=
    (isLimitDiagram_iff_of_iso endpointPairIsoTwoPoints qTwo).1 hqTwoLim
  have hqYBase : simplicialJoinInr (Δ[0] : SSet.{u + 1}) endpointPair.{u + 1} ≫ qY =
      SSet.const e := by
    dsimp only [qY, qTwo]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      ← Category.assoc (simplicialJoinInr _ _) qOver, hqOverBase]
    apply (cancel_epi endpointPairIsoTwoPoints.inv).1
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp, SSet.comp_const]
    apply coprod.hom_ext
    · rw [← Category.assoc, coprod.inl_desc, SSet.const_comp,
        simplicialOvercategoryProjection_overcategoryVertex, SSet.comp_const]
    · rw [← Category.assoc, coprod.inr_desc, SSet.const_comp,
        simplicialOvercategoryProjection_overcategoryVertex, SSet.comp_const]
  have heTrunc : IsTruncatedObject ((n : ℤ) - 1) e := by
    rw [heVal]; exact isTruncatedObject_val _
  have hConstApp : ∀ {K : SSet.{u + 1}} (x : Y _⦋0⦌) (v : K _⦋0⦌),
      (SSet.const x : K ⟶ Y).app (op ⦋0⦌) v = x := fun x v ↦ by
    have h := congrArg SSet.yonedaEquiv (SSet.comp_const (SSet.yonedaEquiv.symm v) x)
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h
  have hqYRange : Subcomplex.range qY ≤ truncatedObjects ((n : ℤ) - 1) Y :=
    hqYLim.range_le_truncatedObjects fun v ↦ by
      have hv := ConcreteCategory.congr_hom (NatTrans.congr_app hqYBase (op ⦋0⦌)) v
      rw [hConstApp] at hv
      change IsTruncatedObject ((n : ℤ) - 1)
        ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) endpointPair.{u + 1} ≫ qY).app (op ⦋0⦌) v)
      rw [hv]; exact heTrunc
  let qX : simplicialLeftCone endpointPair.{u + 1} ⟶ X := Subcomplex.lift qY hqYRange
  have hqXι : qX ≫ ι = qY := Subcomplex.lift_ι qY hqYRange
  have hqXLim : IsLimitDiagram qX :=
    (hqXι.symm ▸ hqYLim).isLimitDiagram_truncatedObjects
  have hqXBase : simplicialJoinInr (Δ[0] : SSet.{u + 1}) endpointPair.{u + 1} ≫ qX =
      SSet.const eX := by
    apply (cancel_mono ι).1
    rw [Category.assoc, hqXι, hqYBase, SSet.const_comp, heVal]
  have hApexY : limitConeApex qY = P := by
    have h1 : limitConeApex qY = πt.app (op ⦋0⦌) (limitConeApex qOver) := by
      dsimp only [limitConeApex, qY, qTwo]
      rw [← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
        SSet.yonedaEquiv_comp]
    rw [h1]
    dsimp only [limitConeApex]
    rw [← ev₁.src_eq]
    have h := congrArg (Y.δ 1) hπev₁
    rw [Edge.map_edge] at h
    have hnat : Y.δ 1 (πt.app (op ⦋1⦌) ev₁.edge) =
        πt.app (op ⦋0⦌) ((simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Y)).δ 1 ev₁.edge) :=
      (NatTrans.naturality_apply πt (SimplexCategory.δ (1 : Fin 2)).op ev₁.edge).symm
    rw [hnat] at h
    exact h.trans p₁.src_eq
  have hLegFalse : (limitConeLeg qY (ULift.up false : endpointPair.{u + 1} _⦋0⦌)).edge = p₁.edge := by
    rw [← hπev₁, Edge.map_edge]
    apply SSet.yonedaEquiv.symm.injective
    rw [limitConeLeg_edge, Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp, hev₁]
    dsimp only [qY, qTwo]
    simp only [← Category.assoc]
    congr 2
    rw [Category.assoc, ← Functor.map_comp]
    congr 1
    simp only [CategoryTheory.prod_comp, Category.id_comp]
    congr 2
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    change (coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ twoPoints).app (op ⦋0⦌)
        (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)) =
      (coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ twoPoints).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    congr 1; apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
  have hLegTrue : (limitConeLeg qY (ULift.up true : endpointPair.{u + 1} _⦋0⦌)).edge = p₂.edge := by
    rw [← hπev₂, Edge.map_edge]
    apply SSet.yonedaEquiv.symm.injective
    rw [limitConeLeg_edge, Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp, hev₂]
    dsimp only [qY, qTwo]
    simp only [← Category.assoc]
    congr 2
    rw [Category.assoc, ← Functor.map_comp]
    congr 1
    simp only [CategoryTheory.prod_comp, Category.id_comp]
    congr 2
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    change (coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ twoPoints).app (op ⦋0⦌)
        (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)) =
      (coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ twoPoints).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    congr 1; apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
  have hPVal : ι.app (op ⦋0⦌) (limitConeApex qX) = P :=
    (SSet.yonedaEquiv_comp (simplicialJoinInl (Δ[0] : SSet.{u + 1}) endpointPair.{u + 1} ≫ qX) ι).symm.trans
      (by rw [Category.assoc, hqXι]; exact hApexY)
  exact ⟨qX, hqXBase, hqXLim, hPVal,
    by rw [limitConeLeg_map_edge, hqXι, hLegFalse],
    by rw [limitConeLeg_map_edge, hqXι, hLegTrue]⟩

/-- Helper: the augmentation vertex `V(-1)` of a geometric realization `V` of `Q ≫ ι` for an
`n`-efficient groupoid `Q` in `τ≤n-1 Y` is `(n - 1)`-truncated. -/
private theorem isTruncatedObject_augmentation_target
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) (n : ℕ)
    (Q : SimplicialObjectIn (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}))
    (hQ : let : (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _; IsNEfficientGroupoid n Q)
    (V : AugmentedSimplicialObjectIn Y)
    (hVreal : IsGeometricRealization (Q ≫ (truncatedObjects ((n : ℤ) - 1) Y).ι) V)
    (hVcech : IsCechNerve V) :
    IsTruncatedObject ((n : ℤ) - 1) (V.app (op ⦋0⦌) augmentedEmptyVertex) := by
  let ι := (truncatedObjects ((n : ℤ) - 1) Y).ι
  have hYfin : AdmitsFiniteColimits Y.op := hY.admitsFiniteColimits_op
  let QY : SimplicialObjectIn Y := Q ≫ ι
  have hVforget : V.forget = QY := hVreal.1
  let a : Y _⦋0⦌ := V.app (op ⦋0⦌) augmentedEmptyVertex
  let e : Y _⦋0⦌ := SSet.yonedaEquiv (QY.degree 0)
  have hfSrc : Y.δ 1 (V.app (op ⦋1⦌) augmentationEdge) = e := by
    change Y.map (SimplexCategory.δ (1 : Fin 2)).op (V.app (op ⦋1⦌) augmentationEdge) = e
    rw [← NatTrans.naturality_apply]
    change V.app (op ⦋0⦌) (augmentedSimplicialObjectIndex.δ 1 augmentationEdge) = e
    rw [augmentationEdge_δ_one]
    have h0 : V.app (op ⦋0⦌) (augmentedSimplexVertex 0) = SSet.yonedaEquiv (V.forget.degree 0) :=
      rfl
    rw [h0, hVforget]
  have hfTgt : Y.δ 0 (V.app (op ⦋1⦌) augmentationEdge) = a := by
    change Y.map (SimplexCategory.δ (0 : Fin 2)).op (V.app (op ⦋1⦌) augmentationEdge) = a
    rw [← NatTrans.naturality_apply]
    change V.app (op ⦋0⦌) (augmentedSimplicialObjectIndex.δ 0 augmentationEdge) = a
    rw [augmentationEdge_δ_zero]
  let f : Edge e a := Edge.mk (V.app (op ⦋1⦌) augmentationEdge) hfSrc hfTgt
  have hVcechOf : IsCechNerveOf V f := ⟨hVcech, rfl⟩
  have hfEff : IsEffectiveEpimorphism f := hVcechOf.isEffectiveEpimorphism_iff.2 hVreal.2
  obtain ⟨t, ht⟩ := exists_isFinal_of_admitsFiniteColimits_op hYfin
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal t).1
    ((isTruncatedObject_neg_two_iff_isFinal t).2 ht)).isTerminal_homotopyCategory
  obtain ⟨et₀, -⟩ := exists_edge_of_homotopyCategory_hom (hterm.from (HomotopyCategory.mk e))
  let et : Edge e t := Edge.mk et₀.edge et₀.src_eq et₀.tgt_eq
  obtain ⟨P, p₁, p₂, sP, hsP, hsPs⟩ := exists_isPullbackSquare_isSquareWithSides
    hY.connectivityAmbient.isCartesianFibration et et
  have heVal : e = ι.app (op ⦋0⦌) (SSet.yonedaEquiv (Q.degree 0)) := by
    dsimp only [e, QY, SimplicialObjectIn.degree]
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  obtain ⟨qX, hqXBase, hqXLim, hPVal, hqXLegF, hqXLegT⟩ :=
    exists_lifted_productCone_truncatedObjects n ht heVal hsP hsPs
  let K : Y _⦋0⦌ := SSet.yonedaEquiv (QY.degree 1)
  obtain ⟨k₁, k₂, σV, hsK, hsKs, hk₁Edge, hk₂Edge⟩ :=
    exists_cechPullbackSquare_of_isCechNerve V hVcech hVforget rfl f rfl
  obtain ⟨gh, hg₁, hg₂⟩ := hsP.exists_hom hsPs.left hsPs.top hsPs.bottom hsPs.right
    (homMk k₁) (homMk k₂) (hterm.hom_ext _ _)
  obtain ⟨g₀, hgEq⟩ := exists_edge_of_homotopyCategory_hom gh
  let g : Edge K P := Edge.mk g₀.edge g₀.src_eq g₀.tgt_eq
  have hgEq' : homMk g = gh := hgEq
  rw [← hgEq'] at hg₁ hg₂
  have hKVal : ι.app (op ⦋0⦌) (SSet.yonedaEquiv (Q.degree 1)) = K := by
    dsimp only [K, QY, SimplicialObjectIn.degree]
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  have hPairComp : groupoidPairCone Q ≫ ι = groupoidPairCone QY := by
    dsimp only [groupoidPairCone, QY]; rw [Category.assoc]
  have hPairLegF : ((limitConeLeg (groupoidPairCone Q)
      (ULift.up false : endpointPair.{u + 1} _⦋0⦌)).map ι).edge = k₁.edge := by
    rw [limitConeLeg_map_edge, hPairComp, hk₁Edge]
  have hPairLegT : ((limitConeLeg (groupoidPairCone Q)
      (ULift.up true : endpointPair.{u + 1} _⦋0⦌)).map ι).edge = k₂.edge := by
    rw [limitConeLeg_map_edge, hPairComp, hk₂Edge]
  have hgTrunc : IsTruncatedMorphism ((n : ℤ) - 2) g :=
    isTruncatedMorphism_matching_of_isNEfficientGroupoid hY n Q hQ qX hqXBase hqXLim
      hKVal hPVal hqXLegF hqXLegT hPairLegF hPairLegT hg₁ hg₂
  exact isTruncatedObject_target_of_isEffectiveEpimorphism_of_kernelPair_truncated
    hY ht hfEff hsP hsPs hsK hsKs hg₁ hg₂ hgTrunc

/-- **Effective groupoids = `n`-efficient groupoids in `τ≤n-1 Y`** for any ∞-topos
`Y : SSet.{u + 1}` and any `n : ℕ`. -/
theorem isEffectiveGroupoid_iff_isNEfficientGroupoid_truncatedObjects
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) (n : ℕ)
    (Q : SimplicialObjectIn (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1})) :
    let : (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    IsEffectiveGroupoid Q ↔ IsNEfficientGroupoid n Q := by
  let X := (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1})
  let ι := (truncatedObjects ((n : ℤ) - 1) Y).ι
  let : X.Quasicategory := fullSubcategory_quasicategory _
  constructor
  · intro hEff
    have hCatN : ∃ (D : SSet.{u + 1}) (f : D ⟶ X),
        IsNCategory (n : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f :=
      ((tfae_categoricalEquivalence_isNCategory (C := X) (n := (n : ℤ)) (by omega)).out 2 3).2
        (fun x y ↦ isTruncatedObject_in_truncatedObjects ((n : ℤ) - 1) y x)
    exact (categoricallyEquivalentToNCategory_iff_forall_effectiveGroupoid_isNEfficient n).1
      hCatN Q hEff
  · intro hQ
    have hYfin : AdmitsFiniteColimits Y.op := hY.admitsFiniteColimits_op
    have hιLex : IsLeftExact ι := isLeftExact_truncatedObjects_ι hYfin ((n : ℤ) - 1)
    let QY : SimplicialObjectIn Y := Q ≫ ι
    have hQI_gpd : IsGroupoidObject QY :=
      hQ.1.comp_of_isLeftExactAt (hιLex.isLeftExactAt _)
    have hDesc : HasColimitDescent.{u, u + 1} Y :=
      fun K _ α hq hK ↦ hY.isColimitDiagram_iff_isCartesianTransformation hq hK
    have hEffY : IsEffectiveGroupoid QY :=
      hDesc.isEffectiveGroupoid hY.admitsSmallColimits QY hQI_gpd
    obtain ⟨V, hVreal, hVcech⟩ := hEffY
    have hVforget : V.forget = QY := hVreal.1
    have haTrunc : IsTruncatedObject ((n : ℤ) - 1) (V.app (op ⦋0⦌) augmentedEmptyVertex) :=
      isTruncatedObject_augmentation_target hY n Q hQ V hVreal hVcech
    -- Lift `V` to `V' : AugmentedSimplicialObjectIn X` with `V' ≫ ι = V`.
    have hVrange : Subcomplex.range V ≤ truncatedObjects ((n : ℤ) - 1) Y := by
      refine range_le_fullSubcategory_of_vertices _ V fun v ↦ ?_
      change IsTruncatedObject ((n : ℤ) - 1) (V.app (op ⦋0⦌) v)
      rcases hv0 : (v.obj 0).unop with ⟨x⟩
      cases x with
      | star =>
        have hv : v = augmentedEmptyVertex :=
          ComposableArrows.ext₀ (Opposite.unop_injective hv0)
        rw [hv]
        exact haTrunc
      | of k =>
        let w : (simplexCategoryNerve.{u + 1}).op _⦋0⦌ :=
          (nerveOpIso (AsSmall.{u + 1} SimplexCategory)).hom.app (op ⦋0⦌)
            (ComposableArrows.mk₀ (op (AsSmall.up.obj k)))
        have hv : simplicialObjectAugmentationInclusion.app (op ⦋0⦌) w = v := by
          dsimp only [simplicialObjectAugmentationInclusion, w]
          change (nerveMap _).app (op ⦋0⦌)
            (((nerveOpIso _).hom ≫ (nerveOpIso _).inv).app (op ⦋0⦌)
              (ComposableArrows.mk₀ (op (AsSmall.up.obj k)))) = v
          rw [Iso.hom_inv_id]
          exact ComposableArrows.ext₀ (Opposite.unop_injective hv0.symm)
        rw [← hv]
        have hVw : V.app (op ⦋0⦌) (simplicialObjectAugmentationInclusion.app (op ⦋0⦌) w) =
            V.forget.app (op ⦋0⦌) w := rfl
        rw [hVw, hVforget]
        exact isTruncatedObject_val (Q.app (op ⦋0⦌) w)
    let V' : AugmentedSimplicialObjectIn X := Subcomplex.lift V hVrange
    have hV'ι : V' ≫ ι = V := Subcomplex.lift_ι V hVrange
    have hV'forget : V'.forget = Q := by
      apply (cancel_mono ι).1
      change V'.forget ≫ ι = QY
      rw [← hVforget, AugmentedSimplicialObjectIn.forget_eq, AugmentedSimplicialObjectIn.forget_eq,
        Category.assoc, hV'ι]
    have hV'cech : IsCechNerve V' := by
      rw [isCechNerve_iff V']
      refine ⟨hV'forget.symm ▸ hQ.1, ?_⟩
      apply IsLimitDiagram.isLimitDiagram_truncatedObjects
      rw [← augmentationPullbackSquare_comp, hV'ι]
      exact ((isCechNerve_iff V).1 hVcech).2
    have hV'real : IsGeometricRealization Q V' := by
      refine ⟨hV'forget, ?_⟩
      obtain ⟨L, hAdj⟩ := hY.isReflectiveSubcategory_truncated (n := (n : ℤ) - 1) (by omega)
      have hιL : AreHomotopic (ι ≫ L) (𝟙 X) :=
        hAdj.areHomotopic_counit (isFullyFaithful_fullSubcategory_ι _)
      have hColimL : IsColimitDiagram (augmentedSimplicialObjectConeEquiv X V' ≫ ι ≫ L) := by
        rw [← Category.assoc]
        have hEq : augmentedSimplicialObjectConeEquiv X V' ≫ ι =
            augmentedSimplicialObjectConeEquiv Y V := by
          rw [← hV'ι]
          rfl
        rw [hEq]
        exact hAdj.isColimitDiagram_comp _ hVreal.2
      have h := isColimitDiagram_comp_iff_of_areHomotopic hιL (augmentedSimplicialObjectConeEquiv X V')
      rw [Category.comp_id] at h
      exact h.1 hColimL
    exact ⟨V', hV'real, hV'cech⟩

/-! ### Section 3: `grothendieckSheaves J = siteSheaves J` -/

private theorem yonedaHomotopyFunctor_eq_printedYonedaHomotopyFunctor (C : SSet.{u}) :
    yonedaHomotopyFunctor C = printedYonedaHomotopyFunctor C := by
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun {x y} f ↦ ?_)
  · induction x using HomotopyCategory.rec with
    | mk x => rfl
  · simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    induction f using HomotopyCategory.hom_rec with
    | comp f g ihf ihg => rw [Functor.map_comp, Functor.map_comp, ihf, ihg]
    | homMk e => rfl

/-- `coveringSieveMonomorphisms J` (from `ZeroToposTheorem`) agrees with
`SiteSheaves.coveringSubobjectMaps J`, so `grothendieckSheaves J = siteSheaves J`. -/
theorem grothendieckSheaves_eq_siteSheaves {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    grothendieckSheaves J = siteSheaves J := by
  rw [siteSheaves_eq_sheavesOnSite J]
  have hSieveEq (m : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C) (c : C _⦋0⦌)
      (htgt : edgeVertex m 1 = printedYonedaVertex c) :
      homotopySieveOfArrow m htgt = inducedSieveOfEdge m c htgt := by
    apply Sieve.ext
    intro d f
    have hGen : ∀ (F : C.HomotopyCategory ⥤ (presheaves C).HomotopyCategory)
        (hF : F = printedYonedaHomotopyFunctor C)
        (hFc : F.obj (HomotopyCategory.mk c) = HomotopyCategory.mk (printedYonedaVertex c)),
        (∃ g : (printedYonedaHomotopyFunctor C).obj d ⟶ HomotopyCategory.mk (edgeSource m),
          g ≫ homMk (edgeOfMap m) ≫ eqToHom (congrArg HomotopyCategory.mk htgt) =
            (printedYonedaHomotopyFunctor C).map f) ↔
        (∃ g : F.obj d ⟶ HomotopyCategory.mk (edgeVertex m 0),
          g ≫ homMk (edgeOfMap m) =
            F.map f ≫ eqToHom (hFc.trans (congrArg HomotopyCategory.mk htgt.symm))) := by
      rintro F rfl hFc
      constructor <;> rintro ⟨g, hg⟩ <;> refine ⟨g, ?_⟩
      · rw [← hg, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      · rw [← Category.assoc, hg, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    exact hGen (yonedaHomotopyFunctor C) (yonedaHomotopyFunctor_eq_printedYonedaHomotopyFunctor C)
      (yonedaHomotopyFunctor_obj_mk C c)
  have hSet : coveringSieveMonomorphisms J = SiteSheaves.coveringSubobjectMaps J := by
    ext m
    constructor
    · rintro ⟨hm, c, htgt, hR⟩
      refine ⟨hm, c, sieveEquivObjectSieve c (inducedSieveOfEdge m c htgt), hR, ?_⟩
      rw [correspondsToSieve_iff_sieveOfArrow_eq m htgt]
      exact congrArg (sieveEquivObjectSieve c) (hSieveEq m c htgt)
    · rintro ⟨hm, c, R, hR, hcorr⟩
      have htgt : edgeVertex m 1 = printedYonedaVertex c := hcorr.1
      refine ⟨hm, c, htgt, ?_⟩
      have hEq := (correspondsToSieve_iff_sieveOfArrow_eq m htgt).1 hcorr
      rwa [← hSieveEq m c htgt, show sieveEquivObjectSieve c (homotopySieveOfArrow m htgt) = R
        from hEq]
  unfold grothendieckSheaves SiteSheaves.sheavesOnSite
  congr 1
  ext F
  change LocalEquivalences.IsLocal (coveringSieveMonomorphisms J) _ ↔
    LocalEquivalences.IsLocal (SiteSheaves.coveringSubobjectMaps J) _
  rw [hSet]

/-! ### Section 4: Site recognition for `τ≤n-1 Y` -/

/-- **Implication `(2) ⇒ (1)` of HTT Theorem 6.4.1.5**: for every ∞-topos `Y : SSet.{u + 1}` and
every `n : ℕ`, there exist a small `n`-category `C : SSet.{u}` admitting finite limits, a
Grothendieck topology `J` on `C`, and a categorical equivalence
`τ≤n-1 Y ⟶ τ≤n-1 (siteSheaves J)`. -/
theorem exists_categoricalEquivalences_truncatedSiteSheaves
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) (n : ℕ) :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory), IsNCategory (n : ℤ) C ∧ AdmitsFiniteColimits C.op ∧
      ∃ (J : InfinityGrothendieckTopology C)
        (g : (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}) ⟶
          (truncatedObjects ((n : ℤ) - 1) (siteSheaves J : SSet.{u + 1}) : SSet.{u + 1})),
        categoricalEquivalences g := by
  cases n with
  | zero =>
    let : (truncatedObjects (-1 : ℤ) Y : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    have h0 : IsLiteralZeroTopos (truncatedObjects (-1 : ℤ) Y : SSet.{u + 1}) :=
      isLiteralZeroTopos_of_exists_infinityTopos ⟨Y, inferInstance, hY, 𝟙 _,
        categoricalEquivalences.of_isIso _⟩
    obtain ⟨C, _, hC0, hCfin, J, e, he⟩ :=
      exists_subterminalGrothendieckSheaves_of_isLiteralZeroTopos h0
    have hEq : (subterminalGrothendieckSheaves J : SSet.{u + 1}) =
        (truncatedObjects (-1 : ℤ) (siteSheaves J : SSet.{u + 1}) : SSet.{u + 1}) := by
      unfold subterminalGrothendieckSheaves
      rw [grothendieckSheaves_eq_siteSheaves J]
    exact ⟨C, inferInstance, hC0, hCfin, J, e ≫ (eqToIso hEq).hom,
      categoricalEquivalences.comp_mem _ _ he (categoricalEquivalences.of_isIso _)⟩
  | succ m =>
    let X := (truncatedObjects (((m + 1 : ℕ) : ℤ) - 1) Y : SSet.{u + 1})
    let : X.Quasicategory := fullSubcategory_quasicategory _
    have hPresY : IsIndPresentableQuasicategory.{u, u + 1} Y :=
      (isPresentableQuasicategory_iff_isIndPresentableQuasicategory Y).1
        (InfinityToposIsSemitopos.isPresentableQuasicategory_of_isInfinityTopos hY)
    have hPresX : IsPresentableQuasicategory.{u, u + 1} X :=
      (isPresentableQuasicategory_iff_isIndPresentableQuasicategory X).2
        (TruncationReflection.exists_accessibleTruncationReflection (k := ((m + 1 : ℕ) : ℤ) - 1)
          (by omega) hPresY).1
    have hUnivX : HasSmallUniversalColimits.{u + 1, u} X :=
      hasSmallUniversalColimits_truncatedObjects hY (by omega)
    have hPushX : IsCartesianPushoutStableArrowClass
        (truncatedEdges X (((m + 1 : ℕ) : ℤ) - 2)) := by
      have hLoc := (TruncatedSubcategoryLocalMorphisms.proposition_6_4_4_7_nTopos hY (m + 1)).2.2
      have hPushColim : ∀ d : (Λ[2, 0] : SSet.{u + 1}) ⟶ X,
          ∃ c : simplicialRightCone (Λ[2, 0] : SSet.{u + 1}) ⟶ X,
            simplicialRightConeDiagram.app _ ≫ c = d ∧ IsColimitDiagram c := fun d ↦ by
        let : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{u + 1}) := fun a ↦
          small_of_injective
            (f := fun v : (Λ[2, 0] : SSet.{u + 1}).obj a ↦ SSet.stdSimplex.objEquiv v.val)
            (fun _ _ h ↦ Subtype.ext (SSet.stdSimplex.objEquiv.injective h))
        exact TruncatedSubcategoryLocalMorphisms.admitsColimitsOfShape_truncatedObjects hY
          (by omega) d
      intro s hs hH0 hV0 h00 h10 h01
      have ⟨hs0, hs1⟩ := (isPushoutSquare_arrow_iff hPushColim s).1 hs
      have hVtx : ∀ (f : (Δ[0] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) (i j : Fin 2),
          SSet.yonedaEquiv f = (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) →
          s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) =
            SSet.yonedaEquiv (f ≫ s) := fun f i j hf ↦ by
        rw [SSet.yonedaEquiv_comp, hf]
      have h00' : arrowVertexEquiv X
          (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) ∈
          truncatedEdges X (((m + 1 : ℕ) : ℤ) - 2) := by
        rw [hVtx (stdSimplex.δ (1 : Fin 2) ≫ arrowSquareHorizontal 0) 0 0
          (Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)),
          Category.assoc]
        exact h00
      have h10' : arrowVertexEquiv X
          (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)) ∈
          truncatedEdges X (((m + 1 : ℕ) : ℤ) - 2) := by
        rw [hVtx (stdSimplex.δ (0 : Fin 2) ≫ arrowSquareHorizontal 0) 1 0
          (Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)),
          Category.assoc]
        exact h10
      have h01' : arrowVertexEquiv X
          (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1)) ∈
          truncatedEdges X (((m + 1 : ℕ) : ℤ) - 2) := by
        rw [hVtx (stdSimplex.δ (0 : Fin 2) ≫ arrowSquareVertical 0) 0 1
          (Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)),
          Category.assoc]
        exact h01
      obtain ⟨hH1, hV1, h11'⟩ := hLoc s hs0 hs1 hH0 hV0 h00' h10' h01'
      refine ⟨hV1, hH1, ?_⟩
      rw [hVtx (stdSimplex.δ (0 : Fin 2) ≫ arrowSquareVertical 1) 1 1
        (Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)),
        Category.assoc] at h11'
      exact h11'
    have hDisX : DisjointCoproductPullback.HasDisjointCoproducts X := by
      let : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := fun d ↦
        small_of_injective (f := fun _ ↦ (PUnit.unit : PUnit.{1}))
          (fun x _ _ ↦ PEmpty.elim ((initial.to ((Functor.const _).obj (PEmpty : Type (u + 1)))).app d x))
      exact NToposGiraud.hasDisjointCoproducts_of_isCartesianPushoutStableArrowClass
        (hUnivX (⊥_ SSet.{u + 1})) hPushX
        (fun x ↦ IsTruncatedMorphism.mono (by omega) (NToposGiraud.const_mem_truncatedEdges x))
        (fun f hf ↦ IsTruncatedMorphism.mono (by omega) hf)
    have hiv : ∀ Q : SimplicialObjectIn X, IsEffectiveGroupoid Q ↔ IsNEfficientGroupoid (m + 1) Q :=
      isEffectiveGroupoid_iff_isNEfficientGroupoid_truncatedObjects hY (m + 1)
    obtain ⟨C, _, hCn, hCfin, J, g, hg⟩ :=
      SiteSheaves.exists_categoricalEquivalences_truncatedSheaves hPresX hUnivX hDisX hiv
    have hEq : (truncatedObjects (((m + 1 : ℕ) : ℤ) - 1) (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) :
        SSet.{u + 1}) =
        (truncatedObjects (((m + 1 : ℕ) : ℤ) - 1) (siteSheaves J : SSet.{u + 1}) : SSet.{u + 1}) := by
      rw [siteSheaves_eq_sheavesOnSite J]
    exact ⟨C, inferInstance, hCn, hCfin, J, g ≫ (eqToIso hEq).hom,
      categoricalEquivalences.comp_mem _ _ hg (categoricalEquivalences.of_isIso _)⟩

end

end HigherToposTheory
