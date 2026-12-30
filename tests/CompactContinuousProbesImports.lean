module

import HigherToposTheory.Chapter7.CompactContinuousProbes

/-! Narrow public-import boundary check for
`HigherToposTheory.Chapter7.CompactContinuousProbes`. -/

open CategoryTheory Limits HigherToposTheory.CompactContinuousProbes
open HigherToposTheory.FiniteInvariantStages

namespace CompactContinuousProbesImportsTest

def exportedDeclarations : List Lean.Name :=
  [ ``CAct,
    ``carrierFunctor,
    ``power,
    ``powerCocone,
    ``finitePower_isColimit,
    ``actionDiagram,
    ``underlying,
    ``conjugate,
    ``conjugate_fixed_iff,
    ``open_conjugate_stabilizer,
    ``internalCocone,
    ``internalIsColimit,
    ``carrierCoconeIsColimit,
    ``carrierFunctor_preservesColimit,
    ``homFn,
    ``asHom,
    ``homFn_inj,
    ``operatorAtLimit,
    ``powerTarget,
    ``stage_conjugate,
    ``homCocone_isColimit,
    ``finite_preserves,
    ``PreservesSmallFilteredProbes,
    ``preservesSmallFilteredProbes_iff_preservesFilteredColimits,
    ``preservesFilteredColimits_coyoneda,
    ``isFinitelyPresentable_of_finite,
    ``preservesSmallFilteredProbes_iff_finite,
    ``preservesFilteredColimits_coyoneda_iff_finite,
    ``finite_iff_preservesFilteredColimits_coyoneda,
    ``isFinitelyPresentable_iff_finite,
    ``finite_iff_isFinitelyPresentable ]

universe u

/-- Every finite invariant stage of an arbitrary continuous discrete action is finitely presentable
and sends internal filtered colimit cocones to colimit cocones under covariant Hom. -/
theorem stage_isFinitelyPresentable_and_maps_internalCocone
    {I G : Type u} [SmallCategory I] [IsFiltered I] [Group G] [TopologicalSpace G] [CompactSpace G]
    (X : CAct G) (s : Stage X.obj) (D : I ⥤ CAct G) :
    IsFinitelyPresentable.{u} ((continuousStages X).obj s) ∧
      Nonempty (IsColimit
        ((coyoneda.obj (Opposite.op ((continuousStages X).obj s))).mapCocone
          (internalCocone D))) := by
  let : Finite (Carrier ((continuousStages X).obj s).obj) := s.2.1.to_subtype
  exact ⟨(finite_iff_isFinitelyPresentable ((continuousStages X).obj s)).mp this,
    ⟨homCocone_isColimit ((continuousStages X).obj s) D⟩⟩

/-- Finite presentability in `CAct G` for compact `G` passes along equivariant surjections on
underlying carriers, together with filtered-colimit preservation of covariant Hom. -/
theorem isFinitelyPresentable_of_equivariant_surjective
    {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    {X Y : CAct G} (p : X ⟶ Y) (hp : Function.Surjective (homFn X p))
    (hX : IsFinitelyPresentable.{u} X) :
    PreservesFilteredColimits (coyoneda.obj (Opposite.op Y)) ∧
      IsFinitelyPresentable.{u} Y := by
  let : Finite (Carrier X.obj) := (isFinitelyPresentable_iff_finite X).mp hX
  have hY : Finite (Carrier Y.obj) := Finite.of_surjective (homFn X p) hp
  exact ⟨(finite_iff_preservesFilteredColimits_coyoneda Y).mp hY,
    (finite_iff_isFinitelyPresentable Y).mp hY⟩

end CompactContinuousProbesImportsTest
