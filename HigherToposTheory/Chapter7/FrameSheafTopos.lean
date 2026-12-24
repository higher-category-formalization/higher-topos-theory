module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter7.ConeLimitObjects
public import HigherToposTheory.Chapter7.LeftExactReflections
public import HigherToposTheory.Chapter7.SievePresheaves

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter7.ColouredWellOrder
import HigherToposTheory.Chapter7.DirectImageSheaves
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import HigherToposTheory.Chapter7.LeftExactReflectionIntersections
import HigherToposTheory.Chapter7.MonotoneCollage
import HigherToposTheory.Chapter7.PointwiseRightKanRestriction
import HigherToposTheory.Chapter7.PresheafReflections
import HigherToposTheory.Chapter7.ReflectiveTopos
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.StrictSheavesOfSpace
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.FunctorFilteredColimits
import all HigherToposTheory.Chapter7.PosetConeCofinality
import all HigherToposTheory.Chapter7.SheafKSheafEquivalence
import all HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms

/-!
# The ∞-topos of sheaves of spaces on a frame

Let `P` be a small frame, that is, a complete lattice in which finite infima distribute over all
suprema. A presheaf `F` of spaces on `P` is a sheaf if `F(sup S)` is the limit of the values `F(x)`
for `x ∈ S`, for every lower set `S` of `P`. We show that the sheaves form an ∞-topos
(`isInfinityTopos_latticeSheafObjects`). For the open subsets of a topological space this is a
special case of [HTT Proposition
6.2.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597).

## Method

The book localizes the presheaves at the covering sieves and shows that this localization is
topological. We use a different argument. A sheaf on `P` is the same as a presheaf `G` of spaces on
the lower sets of `P` such that

1. `G` is the right Kan extension of its restriction to the principal lower sets, and
2. `G` is pulled back along the supremum map from the lower sets to `P`

(`Chapter7/SievePresheaves.lean`). Each of the two conditions defines a left exact reflective
subcategory. For the second one we need that suprema of lower sets commute with finite infima, and
this is where `P` has to be a frame. The intersection of the two subcategories is again left exact
reflective, by the transfinite construction in `Chapter7/LeftExactReflectionIntersections.lean`: the
two reflections are applied in turn. Both subcategories are closed under `κ`-filtered colimits for
some `κ`, and this gives the accessibility.

The composite of the left Kan extension to lower sets with the reflection is the sheafification
functor (`exists_leftAdjoint_latticeSheafObjects_ι`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.PointwiseKanExtension HigherToposTheory.FunctorFilteredColimits
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The sheaves on a complete lattice `P` with values in `C`: the presheaves `F` such that `F(⋁ S)`
is the limit of the values `F(x)` for `x` in `S`, for every lower set `S` of `P`. -/
@[expose] def latticeSheafObjects (P : Type u) [CompleteLattice P] (C : SSet.{u}) :
    ObjectProperty ((ihom (nerve Pᵒᵖ)).obj C).HomotopyCategory :=
  coneLimitObjects (fun S : LowerSet P ↦ posetCone (· ∈ S) (lowerSetSup P S)) C

private theorem small_N {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] : Small.{u} K.N :=
  small_of_injective (β := Σ n : ℕ, K _⦋n⦌) (f := fun x ↦ ⟨x.dim, x.simplex⟩) fun x y h ↦ by
    refine (SSet.N.ext_iff x y).2 ?_
    exact congrArg (fun z : Σ n : ℕ, K _⦋n⦌ ↦ SSet.S.mk z.2) h

private theorem small_nerve (J : Type (u + 1)) [PartialOrder J] [Small.{u} J] :
    FunctorToTypes.Small.{u} (nerve J) := fun d ↦ by
  change Small.{u} (ComposableArrows J d.unop.len)
  refine small_of_injective (f := fun x (i : Fin (d.unop.len + 1)) ↦ x.obj i) fun a b h ↦ ?_
  exact CategoryTheory.Functor.ext (fun i ↦ congrFun h i) fun _ _ _ ↦ Subsingleton.elim _ _

variable (P : Type (u + 1)) [Order.Frame P]

private abbrev rightKanObjects :
    ObjectProperty ((ihom (nerve (LowerSet P)ᵒᵖ)).obj spaces.{u}).HomotopyCategory :=
  coneLimitObjects (fun S ↦ posetCone IsPrincipalLowerSet S) spaces.{u}

private abbrev descentObjects :
    ObjectProperty ((ihom (nerve (LowerSet P)ᵒᵖ)).obj spaces.{u}).HomotopyCategory :=
  coneLimitObjects (fun S ↦ posetCone (· ≤ S) (principalLowerSet P (lowerSetSup P S))) spaces.{u}

private abbrev bothObjects (b : Bool) :
    ObjectProperty ((ihom (nerve (LowerSet P)ᵒᵖ)).obj spaces.{u}).HomotopyCategory :=
  match b with
  | false => rightKanObjects P
  | true => descentObjects P

private instance [Small.{u} P] : Small.{u} (LowerSet P) :=
  small_of_injective (β := Set P) (f := fun S ↦ (S : Set P)) SetLike.coe_injective

private theorem exists_isLeftExactReflection_bothObjects [Small.{u} P] (b : Bool) :
    ∃ η, IsLeftExactReflection (bothObjects P b) η := by
  cases b
  · exact exists_isLeftExactReflection_posetCone _
  · refine exists_isLeftExactReflection_of_galoisInsertion galoisConnection_lowerSetSup
      lowerSetSup_principalLowerSet fun p S T hS hT ↦ ⟨S ⊓ T, inf_le_left, inf_le_right, ?_⟩
    change p ≤ sSup ((S : Set P) ∩ T)
    refine (le_inf hS hT).trans ?_
    change sSup (S : Set P) ⊓ sSup (T : Set P) ≤ _
    rw [sSup_inf_sSup]
    refine iSup₂_le fun x hx ↦ le_sSup ⟨S.lower inf_le_left hx.1, T.lower inf_le_right hx.2⟩

/-- A regular cardinal which is larger than all the cones. -/
private theorem exists_regular_forall [Small.{u} P] : ∃ κ : Cardinal.{u}, κ.IsRegular ∧
    ∀ (b : Bool) {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
      ∀ q : simplicialRightCone K ⟶ (ihom (nerve (LowerSet P)ᵒᵖ)).obj spaces.{u},
        IsColimitDiagram q →
        (∀ k : K _⦋0⦌, bothObjects P b (SSet.HomotopyCategory.mk
          ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) →
        bothObjects P b (SSet.HomotopyCategory.mk (colimitConeApex q)) := by
  let K₁ (S : LowerSet P) := nerve (posetSubBelow IsPrincipalLowerSet S)ᵒᵖ
  let K₂ (S : LowerSet P) := nerve (posetSubBelow (· ≤ S) (principalLowerSet P (lowerSetSup P S)))ᵒᵖ
  have h₁ (S) : Small.{u} (K₁ S).N :=
    let : FunctorToTypes.Small.{u} (K₁ S) := small_nerve_op
    small_N
  have h₂ (S) : Small.{u} (K₂ S).N :=
    let : FunctorToTypes.Small.{u} (K₂ S) := small_nerve_op
    small_N
  let X : LowerSet P ⊕ LowerSet P → Type (u + 1) := Sum.elim (fun S ↦ (K₁ S).N) fun S ↦ (K₂ S).N
  have : ∀ i, Small.{u} (X i) := by
    rintro (S | S)
    · exact h₁ S
    · exact h₂ S
  obtain ⟨κ, hκ, h⟩ := HasCardinalLT.exists_regular_cardinal_forall.{u} X
  refine ⟨κ, hκ, fun b K _ hK q hq hk ↦ ?_⟩
  cases b
  · exact coneLimitObjects_colimitConeApex _ (fun S ↦ h (.inl S)) hK q hq hk
  · exact coneLimitObjects_colimitConeApex _ (fun S ↦ h (.inr S)) hK q hq hk

private theorem exists_isLeftExactReflection_forall_bothObjects [Small.{u} P] :
    ∃ η, IsLeftExactReflection (fun x ↦ ∀ b, bothObjects P b x) η := by
  obtain ⟨κ, hκ, h⟩ := exists_regular_forall P
  choose η hη using exists_isLeftExactReflection_bothObjects P
  obtain ⟨J, _, _, _, _, c, hc⟩ := exists_colouredWellOrder.{u, u + 1} hκ
  let : ((ihom (nerve (LowerSet P)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : FunctorToTypes.Small.{u} (nerve J) := small_nerve J
  exact exists_isLeftExactReflection_forall (bothObjects P) hη
    (fun d ↦ exists_colimitDiagram_functorSpaces d)
    (admitsFiniteLimits_functor _ _ admitsFiniteColimits_op_spaces)
    (hasLeftExactFilteredColimits_functorCategory _ _ admitsFiniteColimits_op_spaces
      hasLeftExactFilteredColimits_spaces) h c
    (fun b ↦ (hc b).1) fun b ↦ (hc b).2

/-- A presheaf on the lower sets of `P` has both properties if and only if it is the right Kan
extension of its restriction to `P` and this restriction is a sheaf. -/
private theorem forall_bothObjects_iff (G : nerve (LowerSet P)ᵒᵖ ⟶ spaces.{u}) :
    (∀ b, bothObjects P b (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ G))) ↔
      IsPointwiseRightKan (posetObjProp IsPrincipalLowerSet) G ∧
        latticeSheafObjects P spaces.{u} (HomotopyCategory.mk (functionSpaceVertexEquiv _ _
          (nerveMap (principalLowerSet P).monotone.functor.op ≫ G))) := by
  have h₁ : bothObjects P false (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ G)) ↔
      IsPointwiseRightKan (posetObjProp IsPrincipalLowerSet) G := by
    refine (coneLimitObjects_mk _ G).trans (Iff.trans ?_
      (isPointwiseRightKan_posetObjProp_iff IsPrincipalLowerSet G).symm)
    refine ⟨fun h x _ ↦ h x, fun h x ↦ ?_⟩
    by_cases hx : IsPrincipalLowerSet x
    · exact isLimitDiagram_posetCone_of_mem G hx
    · exact h x hx
  rw [Bool.forall_bool, h₁]
  refine and_congr_right fun h ↦ ?_
  refine (coneLimitObjects_mk _ G).trans (Iff.trans ?_ (coneLimitObjects_mk _ _).symm)
  exact forall_isLimitDiagram_posetCone_le_iff_descent G ((coneLimitObjects_mk _ G).1 (h₁.2 h))

private def principalIso : nerve Pᵒᵖ ≅
    (fullSubcategory (nerve (LowerSet P)ᵒᵖ) (posetObjProp IsPrincipalLowerSet) : SSet.{u + 1}) :=
  nerveOpOrderIso
    { toFun x := (⟨principalLowerSet P x, x, rfl⟩ : posetSub IsPrincipalLowerSet)
      invFun S := lowerSetSup P S.1
      left_inv x := lowerSetSup_principalLowerSet x
      right_inv S := by
        obtain ⟨_, x, rfl⟩ := S
        exact Subtype.ext (congrArg (principalLowerSet P) (lowerSetSup_principalLowerSet x))
      map_rel_iff' := LowerSet.Iic_le } ≪≫ posetFullIso IsPrincipalLowerSet

private theorem principalIso_hom_ι : (principalIso P).hom ≫
    (fullSubcategory (nerve (LowerSet P)ᵒᵖ) (posetObjProp IsPrincipalLowerSet)).ι =
      nerveMap (principalLowerSet P).monotone.functor.op := by
  rw [principalIso, Iso.trans_hom, Category.assoc, posetFullIso_hom_ι]
  rfl

private theorem exists_limit_rightCommaLink {B : SSet.{u + 1}} [FunctorToTypes.Small.{u} B]
    (T : ObjectProperty B.HomotopyCategory) (x : B _⦋0⦌) (d : rightCommaLink T x ⟶ spaces.{u}) :
    ∃ q : simplicialJoin (Δ[0] : SSet.{u + 1}) (rightCommaLink T x) ⟶ spaces.{u},
      simplicialJoinInr _ _ ≫ q = d ∧ IsLimitDiagram q :=
  (@exists_limitDiagram_spaces _ (small_rightCommaLink T x) d).imp fun _ h ↦ ⟨h.1, h.2.2⟩

private theorem exists_trivialKanFibrations [Small.{u} P] :
    ∃ s : (fullSubcategory _ (fun x ↦ ∀ b, bothObjects P b x) : SSet.{u + 1}) ⟶
        (fullSubcategory _ (latticeSheafObjects P spaces.{u}) : SSet.{u + 1}),
      trivialKanFibrations s ∧ s ≫ (fullSubcategory _ (latticeSheafObjects P spaces.{u})).ι =
        (fullSubcategory _ (fun x ↦ ∀ b, bothObjects P b x)).ι ≫
          (pre (nerveMap (principalLowerSet P).monotone.functor.op)).app spaces.{u} := by
  let : FunctorToTypes.Small.{u} (nerve (LowerSet P)ᵒᵖ) := small_nerve_op
  let s := fullSubcategoryPre (C := spaces.{u}) (P := fun x ↦ ∀ b, bothObjects P b x)
    (Q := latticeSheafObjects P spaces.{u}) (nerveMap (principalLowerSet P).monotone.functor.op)
    fun F hF ↦ (mem_fullSubcategory_obj_zero _ _).2
      ((forall_bothObjects_iff P F).1 ((mem_fullSubcategory_obj_zero _ _).1 hF)).2
  refine ⟨s, trivialKanFibrations_restriction_of_isPointwiseRightKan (principalIso P)
    (principalIso_hom_ι P) (forall_bothObjects_iff P)
    (fun F₀ _ x ↦ exists_limit_rightCommaLink _ x _) (fullSubcategoryPre_ι _ _),
    fullSubcategoryPre_ι _ _⟩

private def presheavesLowerSetIso [Small.{u} P] :
    PresheafAmbient.presheaves.{u, u + 1} (nerve (Shrink.{u} (LowerSet P))) ≅
      (ihom (nerve (LowerSet P)ᵒᵖ)).obj spaces.{u} :=
  let e : nerve (LowerSet P)ᵒᵖ ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Shrink.{u} (LowerSet P))).op :=
    nerveOpLiftIso (orderIsoShrink (LowerSet P)) ≪≫ (SSet.uliftFunctor.{u + 1, u}).mapIso
      (nerveOpIso _)
  uliftFunctorSelfIso.{u + 1} _ ≪≫
    { hom := (pre e.hom).app spaces.{u}
      inv := (pre e.inv).app spaces.{u}
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id,
          MonoidalClosed.pre_id, NatTrans.id_app]
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id,
          MonoidalClosed.pre_id, NatTrans.id_app] }

/-- **Sheaves of spaces on a frame form an ∞-topos.** -/
theorem isInfinityTopos_latticeSheafObjects [Small.{u} P] : IsInfinityTopos.{u, u + 1}
    (fullSubcategory _ (latticeSheafObjects P spaces.{u}) : SSet.{u + 1}) := by
  let : ((ihom (nerve (LowerSet P)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve Pᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (fullSubcategory _ (latticeSheafObjects P spaces.{u}) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨η, hη⟩ := exists_isLeftExactReflection_forall_bothObjects P
  obtain ⟨L, hL, hlex, -⟩ := hη.exists_leftAdjoint
    (admitsFiniteLimits_functor _ _ admitsFiniteColimits_op_spaces)
  obtain ⟨s, hs, -⟩ := exists_trivialKanFibrations P
  obtain ⟨κ, hκ, h⟩ := exists_regular_forall P
  refine isInfinityTopos_of_reflection (presheavesLowerSetIso P) hL hlex hs
    (fun d ↦ exists_colimitDiagram_functorSpaces d) (fun e hx b ↦ ?_) hκ
    fun hK q hq hk b ↦ h b hK q hq fun k ↦ hk k b
  cases b
  · exact coneLimitObjects_of_iso _ e (hx false)
  · exact coneLimitObjects_of_iso _ e (hx true)

/-- **Sheafification on a frame.** Let `P` be a small frame. The inclusion of the sheaves of spaces
on `P` into the presheaves has a left exact left adjoint. -/
theorem exists_leftAdjoint_latticeSheafObjects_ι [Small.{u} P] :
    ∃ a : (ihom (nerve Pᵒᵖ)).obj spaces.{u} ⟶
        (fullSubcategory _ (latticeSheafObjects P spaces.{u}) : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint a (fullSubcategory _ (latticeSheafObjects P spaces.{u})).ι ∧
        IsLeftExact a := by
  let : ((ihom (nerve (LowerSet P)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve Pᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (fullSubcategory _ (latticeSheafObjects P spaces.{u}) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (fullSubcategory _ (fun x ↦ ∀ b, bothObjects P b x) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨η, hη⟩ := exists_isLeftExactReflection_forall_bothObjects P
  obtain ⟨L, hL, hlex, -⟩ := hη.exists_leftAdjoint
    (admitsFiniteLimits_functor _ _ admitsFiniteColimits_op_spaces)
  obtain ⟨s, hs, hsι⟩ := exists_trivialKanFibrations P
  have hs' : categoricalEquivalences s := categoricalEquivalences_of_trivialKanFibrations hs
  obtain ⟨t, hst, hts⟩ := (categoricalEquivalences_iff_exists_inverse s).1 hs'
  have hst := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hst
  have hts := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hts
  obtain ⟨E, hE, hElex⟩ := exists_leftAdjoint_pre_nerveMap_op (principalLowerSet P)
    (fun S ↦ ⟨⊤, fun _ _ ↦ le_top⟩) fun S x y hx hy ↦
      ⟨x ⊓ y, inf_le_left, inf_le_right, fun _ hz ↦ le_inf (hx hz) (hy hz)⟩
  refine ⟨E ≫ L ≫ s, ?_, hElex.comp (hlex.comp (isLeftExact_of_isCategoricalEquivalence
    (.of_categoricalEquivalences _ hs')))⟩
  have h := isQuasicategoryLeftAdjoint_comp _ _ _ _ hE (isQuasicategoryLeftAdjoint_comp _ _ _ _ hL
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id hst hts))
  refine h.of_areHomotopic_right ?_
  rw [Category.assoc, ← hsι, ← Category.assoc]
  simpa only [Category.id_comp] using hts.comp_right _

end

end HigherToposTheory
