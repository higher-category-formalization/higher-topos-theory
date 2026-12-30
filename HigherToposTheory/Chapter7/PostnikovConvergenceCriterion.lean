module

public import HigherToposTheory.Chapter7.PostnikovTowerConvergence
public import HigherToposTheory.Chapter7.PointwiseRightKanRestriction
import all HigherToposTheory.Chapter7.KSheafLocality
import all HigherToposTheory.Chapter7.PostnikovTowerConvergence
import all HigherToposTheory.Chapter5.PostnikovTowers
import all HigherToposTheory.Chapter7.PostnikovTowerExtension
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.PosetSquareFamilies
import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions

/-!
# The criterion of HTT Proposition 5.5.6.26 for convergence of Postnikov towers

We prove the implication of
[HTT Proposition 5.5.6.26](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=517)
(April 9, 2017, printed p. 499) that is used in the proof of HTT Proposition 7.2.1.10: if for every
tower `F : N(ℤ_{≥ 0}^∞)^op ⟶ X` the conditions

1. `F` is a Postnikov tower, and
2. `F` is a limit diagram and its underlying pretower is a Postnikov pretower

are equivalent (`PostnikovCriterion X`), and Postnikov pretowers in `X` have limits, then Postnikov
towers in `X` converge (`HasConvergentPostnikovTowers X`).

## Proof

As in the source, the full subcategory `Post'(X)` of towers satisfying (2) maps to `Post(X)` by a
trivial Kan fibration, by HTT Proposition 4.3.2.15 (dual form,
`trivialKanFibrations_restriction_of_isPointwiseRightKan`). Here `N(ℤ_{≥ 0})^op` is identified with
the full subcategory of `N(ℤ_{≥ 0}^∞)^op` on the finite stages, and a tower is a pointwise right Kan
extension of its restriction exactly when it is a limit diagram: at a finite stage the comma
condition holds automatically, and at `∞` the comma diagram is the underlying pretower
(`isPointwiseRightKan_finiteStage_iff`). If conditions (1) and (2) are equivalent then
`Post'(X) = Post⁺(X)`, and `φ : Post⁺(X) ⟶ Post(X)` is a trivial Kan fibration, hence an
equivalence of ∞-categories.

## Main results

* `trivialKanFibrations_postnikovTowerForget`: under `PostnikovCriterion X` and existence of limits
  of Postnikov pretowers, `φ : Post⁺(X) ⟶ Post(X)` is a trivial Kan fibration.
* `PostnikovCriterion.hasConvergentPostnikovTowers`: the "if" direction of HTT Proposition 5.5.6.26.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod
open HigherToposTheory.PostnikovTowers (pretowerIndex pretowerPosetIncl pretowerIndexIncl
  pretowerVertexDiagram IsPostnikovPretower postnikovTowerForget postnikovTowerForget_ι
  HasConvergentPostnikovTowers)

universe u

namespace HigherToposTheory

open KSheafLocality

noncomputable section

/-! ### The finite stages of `N(ℤ_{≥ 0}^∞)^op` -/

/-- The finite stages `ℤ_{≥ 0} ≃ {a ∈ ℤ_{≥ 0}^∞ | a ≠ ∞}`. -/
private def finiteStageOrderIso : ULift.{u} ℕ ≃o {a : postnikovPoset.{u} // a ≠ ⊤} where
  toFun n := ⟨n, WithTop.coe_ne_top⟩
  invFun a := a.1.untop a.2
  left_inv _ := rfl
  right_inv _ := Subtype.ext (WithTop.coe_untop _ _)
  map_rel_iff' := WithTop.coe_le_coe

/-- The stages below `∞` other than `∞`: `ℤ_{≥ 0} ≃ {a ≤ ∞ | a ≠ ∞}`. -/
private def belowTopOrderIso : ULift.{u} ℕ ≃o {a : postnikovPoset.{u} // a ≤ ⊤ ∧ a ≠ ⊤} where
  toFun n := ⟨n, le_top, WithTop.coe_ne_top⟩
  invFun a := a.1.untop a.2.2
  left_inv _ := rfl
  right_inv _ := Subtype.ext (WithTop.coe_untop _ _)
  map_rel_iff' := WithTop.coe_le_coe

/-- The object property of finite stages on `N(ℤ_{≥ 0}^∞)^op`. -/
private abbrev finiteStage : ObjectProperty postnikovIndex.{u}.HomotopyCategory :=
  posetOpProperty (fun a : postnikovPoset.{u} ↦ a ≠ ⊤)

/-- Every vertex of `N(ℤ_{≥ 0}^∞)^op` is the vertex of an element of `ℤ_{≥ 0}^∞`. -/
private theorem postnikovIndex_vertex_eq (x : postnikovIndex.{u} _⦋0⦌) :
    x = SSet.opObjEquiv.symm (nerveVertex ((SSet.opObjEquiv x).obj 0)) := by
  rw [← nerveVertex_eq, Equiv.symm_apply_apply]

/-- `N(ℤ_{≥ 0})^op` is the full subcategory of `N(ℤ_{≥ 0}^∞)^op` on the finite stages. -/
private def finiteStageIso :
    pretowerIndex.{u} ≅ (fullSubcategory postnikovIndex.{u} finiteStage : SSet.{u}) :=
  opFunctor.mapIso (nerveOrderIso finiteStageOrderIso.{u}) ≪≫ (nerveOpIso _).symm ≪≫
    fullSubcategoryPosetOpIso _

private theorem finiteStageIso_hom_ι :
    finiteStageIso.{u}.hom ≫ (fullSubcategory postnikovIndex.{u} finiteStage).ι =
      pretowerIndexIncl.{u} := by
  simp only [finiteStageIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    fullSubcategoryPosetOpIso_hom_ι]
  apply nerveOp_hom_ext_of_thin
  intro x
  obtain ⟨n, rfl⟩ : ∃ n : ULift.{u} ℕ, x = SSet.opObjEquiv.symm (nerveVertex n) :=
    ⟨_, by rw [← nerveVertex_eq, Equiv.symm_apply_apply]⟩
  change (nerveOpIso _).hom.app (op ⦋0⦌) ((nerveMap (subtypeIncl _).op).app (op ⦋0⦌)
      ((nerveOpIso _).inv.app (op ⦋0⦌) (SSet.opObjEquiv.symm (nerveVertex
        (finiteStageOrderIso.{u} n))))) =
    SSet.opObjEquiv.symm ((nerveMap pretowerPosetIncl.{u}).app (op ⦋0⦌) (nerveVertex n))
  rw [nerveOpIso_inv_nerveVertex]
  change (nerveOpIso _).hom.app (op ⦋0⦌) (nerveVertex (op (n : postnikovPoset.{u}))) = _
  rw [nerveOpIso_hom_nerveVertex]
  rfl

/-- The comma diagram of the finite stages at `∞` is the underlying pretower. -/
private def belowTopIso :
    (nerve {a : postnikovPoset.{u} // a ≤ ⊤ ∧ a ≠ ⊤}).op ≅ pretowerIndex.{u} :=
  opFunctor.mapIso (nerveOrderIso belowTopOrderIso.{u}.symm)

/-- The cone chart, typed as a map out of the join. -/
private abbrev chartJ : simplicialJoin (Δ[0] : SSet.{u}) pretowerIndex.{u} ⟶ postnikovIndex.{u} :=
  towerLeftConeIso.{u}.hom

private theorem inl_chartJ :
    simplicialJoinInl (Δ[0] : SSet.{u}) pretowerIndex.{u} ≫ chartJ.{u} =
      SSet.const postnikovTopVertex.{u} :=
  simplicialLeftConePoint_towerLeftConeIso

private theorem inr_chartJ :
    simplicialJoinInr (Δ[0] : SSet.{u}) pretowerIndex.{u} ≫ chartJ.{u} = pretowerIndexIncl.{u} :=
  simplicialLeftConeDiagram_towerLeftConeIso

private theorem posetDownLeftCone_top :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ belowTopIso.{u}.hom) ≫ chartJ.{u} =
      posetDownLeftCone (fun a : postnikovPoset.{u} ↦ a ≠ ⊤) ⊤ := by
  apply nerveOp_hom_ext_of_thin
  apply sset_hom_ext_simplicialJoin_app
  · rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, posetDownLeftCone_inl,
      inl_chartJ]
    rfl
  · rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, posetDownLeftCone_inr,
      inr_chartJ]
    apply nerveOp_hom_ext_of_thin
    intro x
    obtain ⟨a, rfl⟩ : ∃ a : {a : postnikovPoset.{u} // a ≤ ⊤ ∧ a ≠ ⊤},
        x = SSet.opObjEquiv.symm (nerveVertex a) :=
      ⟨_, by rw [← nerveVertex_eq, Equiv.symm_apply_apply]⟩
    change SSet.opObjEquiv.symm ((nerveMap pretowerPosetIncl.{u}).app (op ⦋0⦌)
        (nerveVertex (belowTopOrderIso.{u}.symm a))) =
      (nerveOpIso _).hom.app (op ⦋0⦌) ((nerveMap (subtypeIncl _).op).app (op ⦋0⦌)
        ((nerveOpIso _).inv.app (op ⦋0⦌) (SSet.opObjEquiv.symm (nerveVertex a))))
    rw [nerveOpIso_inv_nerveVertex]
    change _ = (nerveOpIso _).hom.app (op ⦋0⦌) (nerveVertex (op a.1))
    rw [nerveOpIso_hom_nerveVertex]
    apply congrArg SSet.opObjEquiv.symm
    apply ComposableArrows.ext₀
    exact WithTop.coe_untop _ _

/-- A tower is a pointwise right Kan extension from its finite stages if and only if it is a limit
diagram. -/
private theorem isPointwiseRightKan_finiteStage_iff {X : SSet.{u}} [X.Quasicategory]
    (F : postnikovIndex.{u} ⟶ X) : IsPointwiseRightKan finiteStage.{u} F ↔ IsLimitTower F := by
  let : postnikovIndex.{u}.Quasicategory := quasicategory_op
  have htop : IsLimitDiagram (inducedRightCommaCone finiteStage.{u} F
      (SSet.opObjEquiv.symm (nerveVertex ⊤))) ↔ IsLimitTower F := by
    rw [isLimitDiagram_inducedRightCommaCone_poset_iff]
    change _ ↔ IsLimitDiagram (chartJ.{u} ≫ F)
    rw [isLimitDiagram_of_iso belowTopIso.{u}, ← Category.assoc, posetDownLeftCone_top]
  rw [isPointwiseRightKan_iff]
  refine ⟨fun h ↦ htop.1 (h _), fun h x ↦ ?_⟩
  rw [postnikovIndex_vertex_eq x]
  by_cases ha : (SSet.opObjEquiv x).obj 0 = ⊤
  · rw [ha]
    exact htop.2 h
  · let : (⊤_ SSet.{u}).Quasicategory :=
      (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
    refine (isRelativeLimitDiagram_terminal_iff _).1
      (isRelativeLimitDiagram_inducedRightCommaCone_of_included finiteStage.{u}
        (p := terminal.from X) F _ ?_)
    rw [vertexAt_zero]
    exact ha

/-! ### The trivial fibration `Post⁺(X) ⟶ Post(X)` -/

private theorem towerVertexDiagram_functionSpaceVertexEquiv {X : SSet.{u}}
    (F : postnikovIndex.{u} ⟶ X) :
    towerVertexDiagram (SSet.functionSpaceVertexEquiv _ X F) = F := by
  unfold towerVertexDiagram
  rw [← PosetSquareFamily.functionSpaceVertexEquiv_symm_curry, curry_uncurry]
  exact (SSet.functionSpaceVertexEquiv _ X).symm_apply_apply F

private theorem pretowerVertexDiagram_functionSpaceVertexEquiv {X : SSet.{u}}
    (G : pretowerIndex.{u} ⟶ X) :
    pretowerVertexDiagram (SSet.functionSpaceVertexEquiv _ X G) = G := by
  unfold pretowerVertexDiagram
  rw [← PosetSquareFamily.functionSpaceVertexEquiv_symm_curry, curry_uncurry]
  exact (SSet.functionSpaceVertexEquiv _ X).symm_apply_apply G

/-- **HTT Proposition 5.5.6.26, "if" direction, trivial fibration form.** Suppose that Postnikov
pretowers in `X` have limits and that for every tower conditions (1) and (2) of HTT Proposition
5.5.6.26 are equivalent. Then the forgetful functor `φ : Post⁺(X) ⟶ Post(X)` is a trivial Kan
fibration. -/
theorem trivialKanFibrations_postnikovTowerForget {X : SSet.{u}} [X.Quasicategory]
    (hLim : ∀ G : pretowerIndex.{u} ⟶ X, IsPostnikovPretower G →
      ∃ c : simplicialLeftCone pretowerIndex.{u} ⟶ X,
        simplicialLeftConeDiagram.app pretowerIndex.{u} ≫ c = G ∧ IsLimitDiagram c)
    (hC : PostnikovCriterion X) :
    trivialKanFibrations (postnikovTowerForget X) := by
  let : postnikovIndex.{u}.Quasicategory := quasicategory_op
  refine trivialKanFibrations_restriction_of_isPointwiseRightKan finiteStageIso.{u}
    finiteStageIso_hom_ι (fun F ↦ ?_) (fun F₀ hF₀ x ↦ ?_) (postnikovTowerForget_ι X)
  · change IsPostnikovTower (towerVertexDiagram (SSet.functionSpaceVertexEquiv _ X F)) ↔ _ ∧
      IsPostnikovPretower (pretowerVertexDiagram
        (SSet.functionSpaceVertexEquiv _ X (pretowerIndexIncl.{u} ≫ F)))
    rw [towerVertexDiagram_functionSpaceVertexEquiv, pretowerVertexDiagram_functionSpaceVertexEquiv,
      hC F, isPointwiseRightKan_finiteStage_iff]
  · change IsPostnikovPretower (pretowerVertexDiagram (SSet.functionSpaceVertexEquiv _ X F₀)) at hF₀
    rw [pretowerVertexDiagram_functionSpaceVertexEquiv] at hF₀
    obtain ⟨c, hcG, hc⟩ := hLim F₀ hF₀
    let F : postnikovIndex.{u} ⟶ X := towerLeftConeIso.{u}.inv ≫ c
    have hF : IsPointwiseRightKan finiteStage.{u} F := by
      rw [isPointwiseRightKan_finiteStage_iff]
      have hcF : chartJ.{u} ≫ F = c := towerLeftConeIso.{u}.hom_inv_id_assoc c
      change IsLimitDiagram (chartJ.{u} ≫ F)
      rw [hcF]
      exact hc
    have hiF : pretowerIndexIncl.{u} ≫ F = F₀ := by
      rw [← simplicialLeftConeDiagram_towerCone, towerCone, Iso.hom_inv_id_assoc, hcG]
    refine ⟨inducedRightCommaCone finiteStage.{u} F x, ?_, hF x⟩
    rw [inducedRightCommaCone, coLinkEvaluation_inr_assoc, ← hiF, ← finiteStageIso_hom_ι,
      Category.assoc, Iso.inv_hom_id_assoc]

/-- **HTT Proposition 5.5.6.26, "if" direction.** If Postnikov pretowers in `X` have limits and
for every tower `F` conditions (1) and (2) are equivalent, then Postnikov towers in `X` are
convergent. -/
theorem PostnikovCriterion.hasConvergentPostnikovTowers {X : SSet.{u}} [X.Quasicategory]
    (hC : PostnikovCriterion X)
    (hLim : ∀ G : pretowerIndex.{u} ⟶ X, IsPostnikovPretower G →
      ∃ c : simplicialLeftCone pretowerIndex.{u} ⟶ X,
        simplicialLeftConeDiagram.app pretowerIndex.{u} ≫ c = G ∧ IsLimitDiagram c) :
    HasConvergentPostnikovTowers X :=
  SSet.categoricalEquivalence_of_rlp_monomorphisms (by
    rw [SSet.rlp_monomorphisms]
    exact trivialKanFibrations_postnikovTowerForget hLim hC)

end

end HigherToposTheory
