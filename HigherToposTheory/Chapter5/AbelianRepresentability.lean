module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Subobject
public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# Representable contravariant functors on abelian groups

[HTT Proposition 5.0.0.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=332), printed
p. 314 (April 9, 2017). For abelian groups with carrier in `Type u`, small colimits are
indexed by categories whose objects and morphisms are in `Type u`.

The special adjoint functor theorem applies to the opposite of the abelian group category.
The lifted integers provide a coseparator there. Evaluating the resulting left adjoint at
a singleton gives the representing object.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HigherToposTheory

/-- A set-valued contravariant functor on abelian groups is representable exactly when
it carries small colimits to limits. -/
theorem abelianContravariant_isRepresentable_iff_preservesLimits
    (F : AddCommGrpCat.{u}ᵒᵖ ⥤ Type u) :
    F.IsRepresentable ↔ PreservesLimitsOfSize.{u, u} F := by
  constructor
  · intro h
    let := h
    exact preservesLimits_of_natIso F.representableBy.toIso
  · intro h
    let := h
    let : F.IsRightAdjoint :=
      isRightAdjoint_of_preservesLimits_of_isCoseparating.{u}
        (isCoseparator_coseparator (AddCommGrpCat.{u}ᵒᵖ)) F
    let adj := Adjunction.ofIsRightAdjoint F
    exact Functor.IsRepresentable.mk'
      ((Coyoneda.objOpOp (unop (F.leftAdjoint.obj PUnit))).symm ≪≫
        (adj.corepresentableBy PUnit).toIso ≪≫
        Functor.isoWhiskerLeft F Coyoneda.punitIso ≪≫ F.rightUnitor)

end HigherToposTheory
