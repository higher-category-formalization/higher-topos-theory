module

public import HigherToposTheory.Chapter5.PresentableAdjointFunctor
public import HigherToposTheory.Chapter6.LiteralPresentableSubcategories

/-!
# The converse to Proposition 5.2.3.5 for presentable quasicategories

[HTT Remark 5.2.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=368) (April 2017,
printed p. 350): "Under appropriate set-theoretic hypotheses, one can establish a converse to
Proposition 5.2.3.5. See Corollary 5.5.2.9."

Proposition 5.2.3.5 says that left adjoints preserve colimits and right adjoints preserve limits.
For presentable quasicategories `C` and `D` (Definition 5.5.0.1, at smallness universe `u`) and a
functor `F : C ⟶ D`, the converses are:

* if `F` preserves `u`-small colimits, then `F` has a right adjoint
  (`exists_rightAdjoint_of_preservesSmallColimits_inAmbient`);
* if `F` is accessible (Definition 5.4.2.5) and preserves `u`-small limits, then `F` has a left
  adjoint (`exists_leftAdjoint_of_isAccessibleFunctor_of_preservesSmallLimits_inAmbient`).

Together with Proposition 5.2.3.5 these give the two equivalences
`adjointPreservation_converse_inAmbient`, for simplicial sets in any universe `max (u+1) w`. For
`C D : SSet.{u + 1}` the same equivalences are stated with the printed definitions:
presentability as accessibility in the `Ind_κ` sense of Definition 5.4.2.1 plus small colimits, and
accessibility of `F` as in the printed Definition 5.4.2.5
(`adjointPreservation_converse_of_isIndAccessible`).

The proofs combine the adjoint functor theorem (Corollary 5.5.2.9,
`PresentableAdjointFunctor`) with the comparisons of `LiteralAccessibility` and
`LiteralPresentableSubcategories`. `AdjointPreservationConverse` records that the set-theoretic
hypotheses cannot simply be dropped: the nerves of `Ordinal.{u}` and `Ordinal.{u}ᵒᵈ` give
functors that preserve all small colimits (respectively limits) but have no right (respectively
left) adjoint.
-/

public section

open CategoryTheory SSet

universe u w

namespace HigherToposTheory.AdjointPreservationConverse

/-- **HTT Remark 5.2.3.6 (colimit half).** A functor between presentable quasicategories that
preserves `u`-small colimits has a right adjoint. -/
theorem exists_rightAdjoint_of_preservesSmallColimits_inAmbient
    {C D : SSet.{max (u+1) w}} [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D}
    (hC : IsPresentableQuasicategory.{u, max (u+1) w} C)
    (hD : IsPresentableQuasicategory.{u, max (u+1) w} D)
    (hF : PresheafAmbient.PreservesSmallColimits.{u} F) :
    ∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint F G :=
  (PresentableAdjointFunctor.exists_rightAdjoint_iff_preservesSmallColimits_inAmbient F hC hD).2 hF

/-- **HTT Remark 5.2.3.6 (limit half).** An accessible functor between presentable
quasicategories that preserves `u`-small limits has a left adjoint. -/
theorem exists_leftAdjoint_of_isAccessibleFunctor_of_preservesSmallLimits_inAmbient
    {C D : SSet.{max (u+1) w}} [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D}
    (hC : IsPresentableQuasicategory.{u, max (u+1) w} C)
    (hD : IsPresentableQuasicategory.{u, max (u+1) w} D)
    (hAcc : IsAccessibleFunctor.{u, max (u+1) w} F) (hF : PreservesSmallLimits.{u} F) :
    ∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint G F :=
  (PresentableAdjointFunctor.exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient
    F hC hD).2 ⟨hAcc, hF⟩

/-- **HTT Remark 5.2.3.6 with Proposition 5.2.3.5 (limit half).** A functor between presentable
quasicategories has a left adjoint if and only if it is accessible and preserves `u`-small
limits. -/
theorem exists_leftAdjoint_iff_isAccessibleFunctor_and_preservesSmallLimits_inAmbient
    {C D : SSet.{max (u+1) w}} [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    (hC : IsPresentableQuasicategory.{u, max (u+1) w} C)
    (hD : IsPresentableQuasicategory.{u, max (u+1) w} D) :
    (∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint G F) ↔
      IsAccessibleFunctor.{u, max (u+1) w} F ∧ PreservesSmallLimits.{u} F :=
  PresentableAdjointFunctor.exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient
    F hC hD

/-- **HTT Remark 5.2.3.6.** For presentable quasicategories `C` and `D` and a functor
`F : C ⟶ D`, the converses of both halves of Proposition 5.2.3.5 hold: `F` has a right adjoint if
and only if it preserves `u`-small colimits, and `F` has a left adjoint if and only if it is
accessible and preserves `u`-small limits. -/
theorem adjointPreservation_converse_inAmbient
    {C D : SSet.{max (u+1) w}} [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    (hC : IsPresentableQuasicategory.{u, max (u+1) w} C)
    (hD : IsPresentableQuasicategory.{u, max (u+1) w} D) :
    ((∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint F G) ↔
        PresheafAmbient.PreservesSmallColimits.{u} F) ∧
      ((∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint G F) ↔
        IsAccessibleFunctor.{u, max (u+1) w} F ∧ PreservesSmallLimits.{u} F) :=
  ⟨PresentableAdjointFunctor.exists_rightAdjoint_iff_preservesSmallColimits_inAmbient F hC hD,
    exists_leftAdjoint_iff_isAccessibleFunctor_and_preservesSmallLimits_inAmbient F hC hD⟩

/-- **HTT Remark 5.2.3.6 (limit half, printed definitions).** For `C D : SSet.{u + 1}` that are
accessible in the sense of Definition 5.4.2.1 and admit small colimits, a functor `F : C ⟶ D` has
a left adjoint if and only if it is accessible in the sense of the printed Definition 5.4.2.5 and
preserves small limits. -/
theorem exists_leftAdjoint_iff_isAccessibleFunctor_and_preservesSmallLimits_of_isIndAccessible
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsIndAccessible.{u} C ∧ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} C)
    (hD : IsIndAccessible.{u} D ∧ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} D)
    (F : C ⟶ D) :
    (∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint G F) ↔
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F ∧ PreservesSmallLimits.{u} F := by
  have hC' := isPresentableQuasicategory_iff_isIndAccessible.2 hC
  have hD' := isPresentableQuasicategory_iff_isIndAccessible.2 hD
  rw [← hC'.isAccessibleFunctor_iff_literal F]
  exact exists_leftAdjoint_iff_isAccessibleFunctor_and_preservesSmallLimits_inAmbient.{u, u}
    F hC' hD'

/-- **HTT Remark 5.2.3.6 (printed definitions).** For `C D : SSet.{u + 1}` that are accessible in
the sense of Definition 5.4.2.1 and admit small colimits, and a functor `F : C ⟶ D`: `F` has a right
adjoint if and only if it preserves small colimits, and `F` has a left adjoint if and only if it is
accessible in the sense of the printed Definition 5.4.2.5 and preserves small limits. -/
theorem adjointPreservation_converse_of_isIndAccessible
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsIndAccessible.{u} C ∧ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} C)
    (hD : IsIndAccessible.{u} D ∧ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} D)
    (F : C ⟶ D) :
    ((∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint F G) ↔
        PresheafAmbient.PreservesSmallColimits.{u} F) ∧
      ((∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint G F) ↔
        AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F ∧ PreservesSmallLimits.{u} F) :=
  ⟨PresentableAdjointFunctor.exists_rightAdjoint_iff_preservesSmallColimits_inAmbient.{u, u} F
      (isPresentableQuasicategory_iff_isIndAccessible.2 hC)
      (isPresentableQuasicategory_iff_isIndAccessible.2 hD),
    exists_leftAdjoint_iff_isAccessibleFunctor_and_preservesSmallLimits_of_isIndAccessible hC hD F⟩

end HigherToposTheory.AdjointPreservationConverse
