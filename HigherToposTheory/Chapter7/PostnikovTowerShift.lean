module

public import HigherToposTheory.Chapter7.PostnikovTowerLimits
import all HigherToposTheory.Chapter7.KSheafLocality
import all HigherToposTheory.Chapter7.PostnikovTowerExtension
import all HigherToposTheory.Chapter7.PostnikovTowerConvergence
import all HigherToposTheory.Chapter5.PostnikovTowers
import all HigherToposTheory.Chapter7.PosetConeCofinality
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter4.CofinalComposition

/-!
# Reindexing towers: the first step of the proof of HTT Proposition 7.2.1.10

In the proof of [HTT Proposition 7.2.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=738)
(April 9, 2017, printed p. 720) the implication (2) ⇒ (1) of HTT Proposition 5.5.6.26 is proved by
criterion (∗) of HTT Remark 5.5.6.27: "Reindexing the tower if necessary, we may suppose that for
every `p ≥ q`, the map `X(p) → X(q)` is `(m + q)`-connective. We claim that, in this case, we can
take `k = 0`."

This file makes the reindexing precise. For `k : ℕ` the shift `a ↦ a + k` of `ℤ_{≥ 0}^∞` (fixing
`∞`) induces `postnikovShift k : N(ℤ_{≥ 0}^∞)^op ⟶ N(ℤ_{≥ 0}^∞)^op`. The restriction
`postnikovShift k ≫ F` of a tower `F` is the tower `F(∞) → ⋯ → F(k + 1) → F(k)`. Since the shift
`ℤ_{≥ 0} → ℤ_{≥ 0}` is cofinal, the shifted tower is a limit tower if `F` is (HTT Proposition
4.1.1.8, `isLimitDiagram_restrict_iff_of_op_cofinal`).

The claim "we can take `k = 0`" is the statement `LimitTowerBaseConnective X m`: in a limit tower
whose steps `F(j + 1) ⟶ F(j)` are `(m + j)`-connective, the leg `F(∞) ⟶ F(0)` is `m`-connective.
By reindexing, these statements for all `m` imply `LimitTowerLegsConnective X`.

## Main results

* `postnikovShift k`: the shift of the tower index.
* `IsLimitTower.shift`: shifted limit towers are limit towers.
* `isNConnective_towerLeg_shift_iff`, `isNConnective_towerStep_shift_iff`: the legs and steps of
  the shifted tower are those of the original tower.
* `LimitTowerBaseConnective`: the reduced statement of the source ("we can take `k = 0`").
* `limitTowerLegsConnective_of_forall_limitTowerBaseConnective`: the reindexing step.
* `IsInfinityTopos.hasConvergentPostnikovTowers_of_limitTowerBaseConnective`: HTT Proposition 7.2.1.10,
  conditional on `∀ m, LimitTowerBaseConnective X m`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial CategoryTheory.Prod
open HigherToposTheory.PostnikovTowers (pretowerNerve pretowerIndex pretowerIndexIncl
  HasConvergentPostnikovTowers)

universe u

namespace HigherToposTheory

open KSheafLocality

noncomputable section

/-! ### The shift of `ℤ_{≥ 0}^∞` -/

/-- The shift `n ↦ n + k` of `ℤ_{≥ 0}`. -/
def natShift (k : ℕ) : ULift.{u} ℕ →o ULift.{u} ℕ where
  toFun n := ULift.up (n.down + k)
  monotone' _ _ h := ULift.up_le.2 (Nat.add_le_add_right (ULift.up_le.1 h) k)

/-- The shift `n ↦ n + k` of `ℤ_{≥ 0}^∞`, fixing `∞`. -/
def postnikovPosetShift (k : ℕ) : postnikovPoset.{u} →o postnikovPoset.{u} where
  toFun a := WithTop.map (natShift.{u} k) a
  monotone' a b h := by
    cases b with
    | none => exact le_top
    | some b =>
      cases a with
      | none => exact absurd h (WithTop.not_top_le_coe b)
      | some a => exact WithTop.coe_le_coe.2 ((natShift.{u} k).monotone (WithTop.coe_le_coe.1 h))

/-- The shift of `ℤ_{≥ 0}` as a functor. -/
abbrev natShiftFunctor (k : ℕ) : ULift.{u} ℕ ⥤ ULift.{u} ℕ :=
  (natShift.{u} k).monotone.functor

/-- The shift of `ℤ_{≥ 0}^∞` as a functor. -/
abbrev postnikovShiftFunctor (k : ℕ) : postnikovPoset.{u} ⥤ postnikovPoset.{u} :=
  (postnikovPosetShift.{u} k).monotone.functor

/-- The shift `N(ℤ_{≥ 0}^∞)^op ⟶ N(ℤ_{≥ 0}^∞)^op` by `k`. -/
def postnikovShift (k : ℕ) : postnikovIndex.{u} ⟶ postnikovIndex.{u} :=
  opFunctor.map (nerveMap (postnikovShiftFunctor.{u} k))

/-- The shift `N(ℤ_{≥ 0})^op ⟶ N(ℤ_{≥ 0})^op` by `k`. -/
def pretowerShift (k : ℕ) : pretowerIndex.{u} ⟶ pretowerIndex.{u} :=
  opFunctor.map (nerveMap (natShiftFunctor.{u} k))

private theorem postnikovShift_app_vertexOf (k : ℕ) (a : postnikovPoset.{u}) :
    (postnikovShift.{u} k).app (op ⦋0⦌) (postnikovIndexVertexOf a) =
      postnikovIndexVertexOf (postnikovPosetShift.{u} k a) := by
  change SSet.opObjEquiv.symm ((nerveMap (postnikovShiftFunctor.{u} k)).app (op ⦋0⦌) (postnikovNerveVertex a)) = _
  apply congrArg SSet.opObjEquiv.symm
  apply ComposableArrows.ext₀
  rfl

theorem postnikovShift_app_top (k : ℕ) :
    (postnikovShift.{u} k).app (op ⦋0⦌) postnikovTopVertex.{u} = postnikovTopVertex.{u} :=
  postnikovShift_app_vertexOf k ⊤

theorem postnikovShift_app_nat (k j : ℕ) :
    (postnikovShift.{u} k).app (op ⦋0⦌) (postnikovNatVertex.{u} j) =
      postnikovNatVertex.{u} (j + k) :=
  postnikovShift_app_vertexOf k _

private theorem postnikovIndexEdge_comp_postnikovShift (k : ℕ) {b a : postnikovPoset.{u}}
    (h : b ≤ a) :
    postnikovIndexEdge h ≫ postnikovShift.{u} k =
      postnikovIndexEdge (b := postnikovPosetShift.{u} k b) (a := postnikovPosetShift.{u} k a)
        ((postnikovPosetShift.{u} k).mono h) := by
  rw [postnikovIndexEdge, postnikovShift, ← LeanFormalizations.Quasicategories.opEdgeMap_comp,
    postnikovIndexEdge]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [postnikovNerveEdge, postnikovNerveEdge, SSet.yonedaEquiv_comp]
  apply nerve.ext_of_isThin
  funext i
  fin_cases i <;> rfl

@[reassoc]
theorem postnikovTopToNatEdge_comp_postnikovShift (k j : ℕ) :
    postnikovTopToNatEdge.{u} j ≫ postnikovShift.{u} k = postnikovTopToNatEdge.{u} (j + k) :=
  postnikovIndexEdge_comp_postnikovShift k _

@[reassoc]
theorem postnikovNatToNatEdge_comp_postnikovShift (k : ℕ) {n m : ℕ} (h : n ≤ m) :
    postnikovNatToNatEdge.{u} h ≫ postnikovShift.{u} k =
      postnikovNatToNatEdge.{u} (Nat.add_le_add_right h k) :=
  postnikovIndexEdge_comp_postnikovShift k _

/-! ### Shifted limit towers -/

/-- The cone chart, typed as a map out of the join. -/
private abbrev shiftChart : simplicialJoin (Δ[0] : SSet.{u}) pretowerIndex.{u} ⟶ postnikovIndex.{u} :=
  towerLeftConeIso.{u}.hom

private theorem towerLeftConeIso_comp_postnikovShift (k : ℕ) :
    shiftChart.{u} ≫ postnikovShift.{u} k =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pretowerShift.{u} k) ≫
        shiftChart.{u} := by
  have hl : simplicialJoinInl (Δ[0] : SSet.{u}) pretowerIndex.{u} ≫ shiftChart.{u} =
      SSet.const postnikovTopVertex.{u} :=
    simplicialLeftConePoint_towerLeftConeIso
  have hr : simplicialJoinInr (Δ[0] : SSet.{u}) pretowerIndex.{u} ≫ shiftChart.{u} =
      pretowerIndexIncl.{u} :=
    simplicialLeftConeDiagram_towerLeftConeIso
  apply nerveOp_hom_ext_of_thin
  apply sset_hom_ext_simplicialJoin_app
  · rw [← Category.assoc, hl, SSet.const_comp, postnikovShift_app_top, ← Category.assoc,
      simplicialJoinInl_naturality, Category.id_comp, hl]
  · rw [← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality, hr, Category.assoc, hr,
      pretowerIndexIncl, pretowerShift, postnikovShift, ← Functor.map_comp, ← Functor.map_comp]
    rfl

/-- The tower `F(∞) → ⋯ → F(k + 1) → F(k)`. -/
abbrev shiftTower {X : SSet.{u}} (F : postnikovIndex.{u} ⟶ X) (k : ℕ) : postnikovIndex.{u} ⟶ X :=
  postnikovShift.{u} k ≫ F

private theorem isCofinal_nerveMap_natShift (k : ℕ) :
    IsCofinal (nerveMap (natShiftFunctor.{u} k)) := by
  refine isCofinal_nerveMap_of_directed _ (fun d ↦ ⟨d, ⟨homOfLE (ULift.up_le.2 (by
    change d.down ≤ d.down + k; omega))⟩⟩) fun d ↦ .inl fun a₁ a₂ ⟨f₁⟩ _ ↦ ?_
  have h₁ : d.down ≤ a₁.down + k := ULift.up_le.1 (leOfHom f₁)
  refine ⟨ULift.up (max a₁.down a₂.down), ⟨homOfLE (ULift.up_le.2 ?_)⟩,
    ⟨homOfLE (ULift.up_le.2 (le_max_left _ _))⟩, ⟨homOfLE (ULift.up_le.2 (le_max_right _ _))⟩⟩
  change d.down ≤ max a₁.down a₂.down + k
  omega

/-- The double-opposite isomorphism. -/
private def opOpIso' (X : SSet.{u}) : opFunctor.obj (opFunctor.obj X) ≅ X :=
  SSet.opEquivalence.{u}.counitIso.app X

private theorem opOpIso'_hom_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    opFunctor.map (opFunctor.map f) ≫ (opOpIso' Y).hom = (opOpIso' X).hom ≫ f :=
  SSet.opEquivalence.{u}.counitIso.hom.naturality f

private theorem isCofinal_opFunctor_map_pretowerShift (k : ℕ) :
    IsCofinal (opFunctor.map (pretowerShift.{u} k)) := by
  have h' : opFunctor.map (pretowerShift.{u} k) =
      (opOpIso' pretowerNerve.{u}).hom ≫ nerveMap (natShiftFunctor.{u} k) ≫
        (opOpIso' pretowerNerve.{u}).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact opOpIso'_hom_naturality _
  rw [h']
  exact (isCofinal_of_isIso _).comp ((isCofinal_nerveMap_natShift k).comp (isCofinal_of_isIso _))

/-- **Reindexing limit towers.** If `F` is a limit tower, then so is the shifted tower
`F(∞) → ⋯ → F(k + 1) → F(k)`: the shift of `ℤ_{≥ 0}` is cofinal (HTT Proposition 4.1.1.8). -/
theorem IsLimitTower.shift {X : SSet.{u}} [X.Quasicategory] {F : postnikovIndex.{u} ⟶ X}
    (hF : IsLimitTower F) (k : ℕ) : IsLimitTower (shiftTower F k) := by
  unfold IsLimitTower towerCone at hF ⊢
  change IsLimitDiagram ((shiftChart.{u} ≫ postnikovShift.{u} k) ≫ F)
  rw [towerLeftConeIso_comp_postnikovShift, Category.assoc]
  exact (isLimitDiagram_restrict_iff_of_op_cofinal (isCofinal_opFunctor_map_pretowerShift k)
    (towerLeftConeIso.{u}.hom ≫ F)).1 hF

/-! ### Legs and steps of shifted towers -/

/-- Connectivity of an edge depends only on the underlying `1`-simplex. -/
theorem isNConnective_congr_edge {C : SSet.{u}} {a b a' b' : C _⦋0⦌} (n : WithBot (WithTop ℕ))
    (e : Edge a b) (e' : Edge a' b') (h : e.edge = e'.edge) :
    IsNConnective n e ↔ IsNConnective n e' := by
  obtain rfl : a = a' := e.src_eq.symm.trans (h ▸ e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans (h ▸ e'.tgt_eq)
  obtain rfl : e = e' := Edge.ext h
  rfl

private theorem towerLeg_shift_edge {X : SSet.{u}} (F : postnikovIndex.{u} ⟶ X) (k j : ℕ) :
    (towerLeg (shiftTower F k) j).edge = (towerLeg F (j + k)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_towerLeg_edge, yonedaEquiv_symm_towerLeg_edge,
    postnikovTopToNatEdge_comp_postnikovShift_assoc]

private theorem towerStep_shift_edge {X : SSet.{u}} (F : postnikovIndex.{u} ⟶ X) (k j : ℕ) :
    (towerStep (shiftTower F k) j).edge = (towerStep F (j + k)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_towerStep_edge, yonedaEquiv_symm_towerStep_edge,
    postnikovNatToNatEdge_comp_postnikovShift_assoc]
  congr 2
  omega

/-- The leg `j` of the shifted tower is the leg `j + k` of the tower. -/
theorem isNConnective_towerLeg_shift_iff {X : SSet.{u}} (F : postnikovIndex.{u} ⟶ X) (k j : ℕ)
    (n : WithBot (WithTop ℕ)) :
    IsNConnective n (towerLeg (shiftTower F k) j) ↔ IsNConnective n (towerLeg F (j + k)) :=
  isNConnective_congr_edge n _ _ (towerLeg_shift_edge F k j)

/-- The step `j` of the shifted tower is the step `j + k` of the tower. -/
theorem isNConnective_towerStep_shift_iff {X : SSet.{u}} (F : postnikovIndex.{u} ⟶ X) (k j : ℕ)
    (n : WithBot (WithTop ℕ)) :
    IsNConnective n (towerStep (shiftTower F k) j) ↔ IsNConnective n (towerStep F (j + k)) :=
  isNConnective_congr_edge n _ _ (towerStep_shift_edge F k j)

/-! ### Reduction to the base leg -/

/-- The claim in the proof of HTT Proposition 7.2.1.10 that "we can take `k = 0`", for a fixed
`m`: in a limit tower `F` whose steps `F(j + 1) ⟶ F(j)` are `(m + j)`-connective, the leg
`F(∞) ⟶ F(0)` is `m`-connective. (Composites of steps are then `(m + q)`-connective from `F(p)` to
`F(q)` for `p ≥ q`, which is the source's hypothesis.) -/
@[expose]
def LimitTowerBaseConnective (X : SSet.{u}) (m : ℕ) : Prop :=
  ∀ F : postnikovIndex.{u} ⟶ X, IsLimitTower F →
    (∀ j : ℕ, IsNConnective (((m + j : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (towerStep F j)) →
    IsNConnective (((m : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (towerLeg F 0)

/-- **Reindexing step of the proof of HTT Proposition 7.2.1.10.** If the base legs of limit
towers with `(m + j)`-connective steps are `m`-connective for every `m`, then in every limit tower
with `(j + 1)`-connective steps the leg `F(∞) ⟶ F(k)` is `(k + 1)`-connective: apply the base
statement with `m = k + 1` to the shifted tower `F(∞) → ⋯ → F(k + 1) → F(k)`. -/
theorem limitTowerLegsConnective_of_forall_limitTowerBaseConnective {X : SSet.{u}}
    [X.Quasicategory] (h : ∀ m : ℕ, LimitTowerBaseConnective X m) :
    LimitTowerLegsConnective X := by
  intro F hF hstep k
  have hbase := h (k + 1) (shiftTower F k) (hF.shift k) fun j ↦ by
    rw [isNConnective_towerStep_shift_iff, show k + 1 + j = j + k + 1 by omega]
    exact hstep (j + k)
  rwa [isNConnective_towerLeg_shift_iff, Nat.zero_add] at hbase

/-- **HTT Proposition 7.2.1.10, reduced to the base legs.** Let `X` be an ∞-topos which is locally
of homotopy dimension `≤ n`. If for every `m` the base legs of limit towers with `(m + j)`-connective
steps are `m`-connective (the claim "we can take `k = 0`" of the source proof), then Postnikov
towers in `X` are convergent. -/
theorem IsInfinityTopos.hasConvergentPostnikovTowers_of_limitTowerBaseConnective {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {n : WithBot ℕ}
    (hn : IsLocallyOfHomotopyDimensionLE.{u} X n) (h : ∀ m : ℕ, LimitTowerBaseConnective X m) :
    letI := hX.connectivityAmbient.quasicategory
    HasConvergentPostnikovTowers X :=
  letI := hX.connectivityAmbient.quasicategory
  hX.hasConvergentPostnikovTowers_of_limitTowerLegsConnective hn
    (limitTowerLegsConnective_of_forall_limitTowerBaseConnective h)

end

end HigherToposTheory
