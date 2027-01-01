module

public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredConeWeights
public import HigherToposTheory.Chapter1.CoherentRealizationOpposite
public import HigherToposTheory.Chapter3.UniversalRightFibrationAmbient
public import LeanFormalizations.Quasicategories.SubdivisionRightCone
public import LeanFormalizations.Quasicategories.OvercategoryOpposite

public section

open CategoryTheory EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.EndpointChain

noncomputable section

variable (P : Type u) [PartialOrder P]

private def upPoset : P ⥤ ULift.{u+1,u} P :=
  (show Monotone (ULift.up : P → ULift.{u+1,u} P) from fun _ _ h ↦ h).functor

private def downPoset : ULift.{u+1,u} P ⥤ P :=
  (show Monotone (ULift.down : ULift.{u+1,u} P → P) from fun _ _ h ↦ h).functor

/-- Degreewise lifting of the nerve of a poset is the nerve of its lifted
order, with the same labels at every stage. -/
def posetNerveULiftIso :
    (SSet.uliftFunctor.{u+1,u}).obj (nerve P) ≅ nerve (ULift.{u+1,u} P) where
  hom :=
    { app := fun _ ↦ ↾fun x ↦ x.down ⋙ upPoset P
      naturality := by intros; rfl }
  inv :=
    { app := fun _ ↦ ↾fun x ↦ ULift.up (x ⋙ downPoset P)
      naturality := by intros; rfl }
  hom_inv_id := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨f⟩
    apply ULift.ext
    apply nerve.ext_of_isThin
    rfl
  inv_hom_id := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro f
    apply nerve.ext_of_isThin
    rfl

private def properPosetIso : P ≃o {p : WithTop P // p ≠ ⊤} where
  toFun := fun p ↦ ⟨↑p, WithTop.coe_ne_top⟩
  invFun := fun p ↦ p.val.untop p.property
  left_inv _ := rfl
  right_inv _p := Subtype.ext (WithTop.coe_untop _ _)
  map_rel_iff' := WithTop.coe_le_coe

private def properPosetNerveIso : nerve P ≅ nerve {p : WithTop P // p ≠ ⊤} := by
  let e := properPosetIso P
  let i := nerveFunctor.mapIso (Cat.isoOfEquiv (C := Cat.of P)
    (D := Cat.of {p : WithTop P // p ≠ ⊤}) e.equivalence e.symm_apply_apply e.apply_symm_apply)
  exact
    { hom := nerveMap (properPosetIso P).monotone.functor
      inv := nerveMap (properPosetIso P).symm.monotone.functor
      hom_inv_id := i.hom_inv_id
      inv_hom_id := i.inv_hom_id }

/-- Identify the original one-tip cone with the nerve of the poset with
one new top element. -/
def topFlagRightConeChart : simplicialRightCone (nerve P) ≅ nerve (WithTop P) :=
  simplicialRightConeFunctor.mapIso (properPosetNerveIso P) ≪≫
    posetNerveRightConeIso (WithTop P)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem topFlagRightConeChart_base :
    simplicialRightConeDiagram.app (nerve P) ≫ (topFlagRightConeChart P).hom =
      nerveMap ((show Monotone (fun x : P ↦ (x : WithTop P)) from
        fun _ _ h ↦ WithTop.coe_le_coe.2 h).functor) := by
  simp only [topFlagRightConeChart, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc]
  rw [← simplicialRightConeDiagram.naturality, Category.assoc]
  change (properPosetNerveIso P).hom ≫ LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫
    (posetNerveRightConeIso (WithTop P)).hom = _
  rw [posetNerveRightConeIso_inl]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro f
  apply nerve.ext_of_isThin
  funext k
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
  exact nerveSubsetInclusion_app_obj _ _ _

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem topFlagRightConeChart_apex :
    simplicialRightConePoint.app (nerve P) ≫ (topFlagRightConeChart P).hom =
      SSet.const (ComposableArrows.mk₀ (⊤ : WithTop P)) := by
  simp only [topFlagRightConeChart, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc]
  rw [← simplicialRightConePoint.naturality]
  exact posetNerveRightConeIso_inr (WithTop P)

/-- The opposite presentation of the original cone, with the same original
stages. -/
def topFlagLeftConeChart : simplicialLeftCone (nerve P).op ≅ (nerve (WithTop P)).op :=
  (oppositeUnderJoinSimplexIso (nerve P) ⦋0⦌).symm ≪≫ SSet.opFunctor.mapIso (topFlagRightConeChart P)

/-- The actual enriched coherent realization of the one-tip cone is the
opposite of the finite flag category of the poset with its added top. -/
def topFlagRealizationChart :
    oppositeFlags (WithTop P) ≅ coherentRealization.obj (simplicialLeftCone (nerve P).op) :=
  NativeCoherentOpposite.enrichedOp.mapIso (realizationIso (WithTop P)) ≪≫
    (NativeCoherentOpposite.coherentRealizationOpIso.app (nerve (WithTop P))).symm ≪≫
    coherentRealization.mapIso (topFlagLeftConeChart P).symm

/-- Adjunction identifies an original opposite coherent cone with an
enriched functor out of the actual finite-flag model of its cone. -/
def labelFromTopFlagCone (Q : Type (u + 1)) [PartialOrder Q]
    (c : simplicialLeftCone (nerve Q).op ⟶ ambientOppositeCatInfinity.{u}) :
    oppositeFlags (WithTop Q) ⟶ ambientOppositeQuasicategories.{u} :=
  (topFlagRealizationChart Q).hom ≫ (coherentRealizationAdjunction.homEquiv _ _).symm c

end

end HigherToposTheory.EndpointChain
