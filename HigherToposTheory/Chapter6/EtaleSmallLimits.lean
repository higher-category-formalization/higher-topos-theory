module

public import HigherToposTheory.Chapter6.EtaleGeometricMorphisms
public import HigherToposTheory.Chapter5.PresentableAdjointFunctor
import HigherToposTheory.Chapter6.ColimitPreservingFunctorAccessibility
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter7.InfinityToposConnectivity

/-!
# The small-limit condition for étale morphisms

[HTT Proposition 6.3.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=640),
April 2017, printed p. 622, condition (1). The specified inverse image has
a right adjoint, so it preserves small colimits and is accessible. This
discharges the accessibility hypothesis of Corollary 5.5.2.9. In the
recognition criterion the other two conditions then apply to every unit
of a left adjoint to that same inverse image.
-/

public section

open CategoryTheory SSet
open HigherToposTheory.PresentableAdjointFunctor HigherToposTheory.InfinityToposIsSemitopos

universe u w

namespace HigherToposTheory.GeometricMorphism

/-- The original inverse image admits a left adjoint precisely when it
preserves small limits. The accessibility witness comes from its given
right adjoint, with the same smallness universe as the two topoi. -/
theorem exists_leftAdjoint_iff_preservesSmallLimits
    {X Y : SSet.{max (u + 1) w}} [X.Quasicategory] [Y.Quasicategory]
    (π : GeometricMorphism.{u, w} Y X) :
    (∃ f : Y ⟶ X, IsQuasicategoryLeftAdjoint f π.inverseImage) ↔
      PreservesSmallLimits.{u} π.inverseImage := by
  have hX := isPresentableQuasicategory_of_isInfinityTopos π.targetTopos
  have hY := isPresentableQuasicategory_of_isInfinityTopos π.sourceTopos
  have hColim : PresheafAmbient.PreservesSmallColimits.{u, max (u + 1) w} π.inverseImage :=
    (exists_rightAdjoint_iff_preservesSmallColimits_inAmbient.{u, w} π.inverseImage hX hY).1
      ⟨π.pushforward, π.adjunction⟩
  have hCont := isSmallKappaContinuous_of_preservesSmallColimits.{u, max (u + 1) w}
    hX.2 hColim Cardinal.isRegular_aleph0
  exact (exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient.{u, w}
    π.inverseImage hX hY).trans (and_iff_right ⟨_, hCont⟩)

/-- The alternative form of HTT Proposition 6.3.5.11. Small-limit
preservation supplies a left adjoint, so the test on its units is
nonvacuous. The two remaining conditions use the original conservative
functor and the actual adjunct pullback squares. -/
theorem isEtale_iff_preservesSmallLimits {X Y : SSet.{u + 1}}
    [X.Quasicategory] [Y.Quasicategory] (π : GeometricMorphism.{u, u + 1} Y X) :
    π.IsEtale ↔ PreservesSmallLimits.{u} π.inverseImage ∧
      ∀ (f : Y ⟶ X) (η : AdjunctionUnitTransformation f π.inverseImage), η.IsUnit →
        (mapHomotopyCategory f).ReflectsIsomorphisms ∧ η.AdjunctSquaresPreservePullbacks := by
  constructor
  · intro h
    obtain ⟨f, η, hη, _⟩ := π.isEtale_iff.mp h
    refine ⟨π.exists_leftAdjoint_iff_preservesSmallLimits.mp
      ⟨f, (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η, hη⟩⟩, ?_⟩
    intro g θ hθ
    obtain ⟨z, hz⟩ := π.sourceTopos.connectivityAmbient.exists_isFinal
    exact (hθ.isEtaleInverseImage_iff π.sourceTopos.connectivityAmbient.isCartesianFibration hz
      π.targetTopos.connectivityAmbient.isCartesianFibration).mp h
  · rintro ⟨hLim, h⟩
    obtain ⟨f, hf⟩ := π.exists_leftAdjoint_iff_preservesSmallLimits.mpr hLim
    obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hf
    exact π.isEtale_iff.mpr ⟨f, η, hη, h f η hη⟩

end HigherToposTheory.GeometricMorphism
