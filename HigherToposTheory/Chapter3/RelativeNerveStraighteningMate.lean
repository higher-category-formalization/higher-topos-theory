module

public import HigherToposTheory.Chapter2.ContravariantModelStructure
public import HigherToposTheory.Chapter3.MarkedRelativeNerveUnstraightening
public import HigherToposTheory.Chapter3.RelativeNerveComparisonNaturality
import all HigherToposTheory.Chapter3.MarkedRelativeNerveUnstraightening

/-!
# The straightening comparison for the relative nerve

[HTT Remarks 3.2.5.10 and 3.2.5.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=215)
(April 9, 2017, printed pp. 197, 201).

For a small category `C` and a simplicial set `X` over the nerve of `C`, this file gives the map
`α_C(X) : St_φ(Xᵒᵖ) ⟶ 𝔉_X(C)ᵒᵖ` as the mate of the comparison of the opposite relative nerve
with coherent unstraightening. Forgetting the markings of the marked comparison gives this map
for the underlying simplicial set.

The identification of `St_φ(N(P)ᵒᵖ)` with nerves of posets of chains in Remark 3.2.5.10 (3) is false
as printed and is not used here. See `Examples/RelativeNerveChainModelCounterexample.lean`
(Hub #3639).
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeNerve

noncomputable section

variable {C : Type u} [SmallCategory C]

set_option backward.isDefEq.respectTransparency false in
/-- Objectwise opposites of ordinary diagrams, as a functor to enriched presheaves on the
opposite category (HTT Notation 3.2.5.9). -/
@[expose] def ordinaryOppositePresheafFunctor (C : Type u) [SmallCategory C] :
    (C ⥤ SSet.{u}) ⥤ SimplicialPresheafDiagram (OrdinaryOppositeBase C) where
  obj F := ⟨ordinaryOppositePresheaf F⟩
  map η := ordinaryOppositePresheafMap η
  map_id F := by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    exact (ordinaryOppositePresheafMap_component (𝟙 F) (show Cᵒᵖ from x).unop).trans
      ((SSet.opFunctor.map_id _).trans
        (SimplicialPresheafDiagram.component_id ⟨ordinaryOppositePresheaf F⟩ x).symm)
  map_comp η θ := by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    exact (ordinaryOppositePresheafMap_component (η ≫ θ) (show Cᵒᵖ from x).unop).trans
      ((SSet.opFunctor.map_comp _ _).trans ((congrArg₂ (· ≫ ·)
        (ordinaryOppositePresheafMap_component η _)
        (ordinaryOppositePresheafMap_component θ _)).symm.trans
          (SimplicialPresheafDiagram.component_comp _ _ x).symm))

/-- The component of the opposite of a map of diagrams is the opposite of its component. -/
theorem component_ordinaryOppositePresheafFunctor_map {F G : C ⥤ SSet.{u}} (η : F ⟶ G) (c : C) :
    SimplicialPresheafDiagram.component ((ordinaryOppositePresheafFunctor C).map η) (op c) =
      SSet.opFunctor.map (η.app c) :=
  ordinaryOppositePresheafMap_component η c

/-- The unmarked comparison of the relative nerve with coherent unstraightening, natural in the
diagram. -/
@[expose] def relativeNerveToCoherentUnstraighteningNat (C : Type u) [SmallCategory C] :
    relativeNerveFunctor (C := C) ⋙ overOpFunctor (nerve C) ⟶
      ordinaryOppositePresheafFunctor C ⋙
        coherentUnstraighteningFunctor (ordinaryOppositeAugmentation C) where
  app F := relativeNerveToCoherentUnstraightening F
  naturality _ _ η := (relativeNerveToCoherentUnstraightening_naturality η
    ((ordinaryOppositePresheafFunctor C).map η)
    (component_ordinaryOppositePresheafFunctor_map η)).symm

/-- The comparison `α_C(X) : St_φ(Xᵒᵖ) ⟶ 𝔉_X(C)ᵒᵖ` of HTT Remark 3.2.5.10, natural in `X`.
It is defined as the mate of `relativeNerveToCoherentUnstraighteningNat`. -/
def relativeNerveStraighteningComparison (C : Type u) [SmallCategory C] :
    overOpFunctor (nerve C) ⋙ coherentStraighteningFunctor (ordinaryOppositeAugmentation C) ⟶
      leftAdjointFunctor (C := C) ⋙ ordinaryOppositePresheafFunctor C where
  app X := ((coherentStraighteningAdjunction (ordinaryOppositeAugmentation C)).homEquiv _ _).symm
    ((overOpFunctor (nerve C)).map (adjunction.unit.app X) ≫
      relativeNerveToCoherentUnstraightening (leftAdjointFunctor.obj X))
  naturality X Y f := by
    let adj := coherentStraighteningAdjunction (ordinaryOppositeAugmentation C)
    have hn := (relativeNerveToCoherentUnstraighteningNat C).naturality (leftAdjointFunctor.map f)
    refine (adj.homEquiv_naturality_left_symm _ _).symm.trans
      (Eq.trans (congrArg (adj.homEquiv _ _).symm ?_) (adj.homEquiv_naturality_right_symm _ _))
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) hn).trans (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ relativeNerveToCoherentUnstraightening _) ?_
    exact ((overOpFunctor (nerve C)).map_comp _ _).symm.trans
      ((congrArg _ (adjunction.unit.naturality f)).trans ((overOpFunctor (nerve C)).map_comp _ _))

/-- The transpose of `α_C(X)` is the opposite of the unit of `𝔉_•(C) ⊣ N_•(C)` followed by the
comparison with coherent unstraightening. -/
theorem homEquiv_relativeNerveStraighteningComparison (X : Over (nerve C)) :
    (coherentStraighteningAdjunction (ordinaryOppositeAugmentation C)).homEquiv _ _
        ((relativeNerveStraighteningComparison C).app X) =
      (overOpFunctor (nerve C)).map (adjunction.unit.app X) ≫
        relativeNerveToCoherentUnstraightening (leftAdjointFunctor.obj X) :=
  Equiv.apply_symm_apply _ _

/-- Forgetting markings in the marked comparison gives the unmarked comparison. -/
theorem markedRelativeNerveStraighteningComparison_app_hom (X : MarkedSSetOver (nerve C)) :
    ((markedRelativeNerveStraighteningComparison C).app X).hom =
      (relativeNerveStraighteningComparison C).app ((MarkedSSet.forgetOver (nerve C)).obj X) :=
  (coherentMarkedStraighteningAdjunction_homEquiv_symm_hom _ _ _ _).trans
    (congrArg ((coherentStraighteningAdjunction (ordinaryOppositeAugmentation C)).homEquiv _ _).symm
      (Over.OverMorphism.ext rfl))

end

end HigherToposTheory.RelativeNerve
