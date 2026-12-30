module

public import HigherToposTheory.Chapter6.EtaleGroupoidResolution
import all HigherToposTheory.Chapter6.EtaleGroupoidResolution.Components
import all HigherToposTheory.Chapter6.EtaleGroupoidResolution.SmallFibers
import all HigherToposTheory.Chapter6.EtaleGroupoidResolution.Reflection
import all HigherToposTheory.Chapter6.EtaleGroupoidResolution.RestrictedFibers
import all HigherToposTheory.Chapter6.EtaleRepresentability.NativeTarget
import all HigherToposTheory.Chapter6.EtaleRepresentability.YonedaFamily
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
import HigherToposTheory.Chapter6.LTopRTopDuality
import all HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
import all HigherToposTheory.Chapter6.RepresentableToposSheaves
import all HigherToposTheory.Chapter6.LTopRepresentableSheaves
import HigherToposTheory.Chapter6.LTopSheafRestrictionAndLegs
import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Converse

/-! HTT Lemma 6.3.5.15, p. 625 and pp. 633–635.
The two applications of Lemma 6.3.5.25 use the same arrow criterion.
The first gives the represented source, the second detects the étale edge. -/

section
universe u
open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.GroupoidResolution
open HigherToposTheory.SimplicialObjectRestriction
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.RepresentableToposSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod
open HigherToposTheory.LTopRepresentableSheaves
namespace HigherToposTheory.EtaleGroupoidResolution
open EtaleRepresentableUniversal
private structure NativeInputs where

  isInfinityTopos_lTopSheaves : IsInfinityTopos.{u + 1, u + 2} (lTopSheaves.{u} : SSet.{u + 2})

  preservesSmallColimits_lTopSheafRestriction :
    ∀ {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X),
      PresheafAmbient.PreservesSmallColimits.{u} (lTopSheafRestriction.{u} hX)

  representable_of_universal_smallFibers :
    ∀ {e : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})},
      IsUniversalLTopSheafMorphism.{u} e →
      HasEssentiallySmallLTopSheafFibers.{u} e →
      essImageProperty nativeEmbedding (SSet.HomotopyCategory.mk (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) →
      essImageProperty nativeEmbedding (SSet.HomotopyCategory.mk (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))

  isEtale_of_universal_smallFibers :
    ∀ {v w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v w),
      IsUniversalLTopSheafMorphism.{u} (SSet.yonedaEquiv.symm e.edge ≫ nativeEmbedding) →
      HasEssentiallySmallLTopSheafFibers.{u} (SSet.yonedaEquiv.symm e.edge ≫ nativeEmbedding) →
      e.edge ∈ rTopEt.{u}.obj (op ⦋1⦌)

  universal : ∀ {α : (Δ[1] : SSet.{u+2}) ⟶ (lTopSheaves.{u} : SSet.{u+2})},
    IsRepresentableByEtaleMorphism α → IsUniversalLTopSheafMorphism α

private noncomputable def nativeInputs (h : NativeInputs.{u}) : EtaleSheafInputs.{u} where
  yoneda := nativeEmbedding
  yoneda_isFullyFaithful := nativeFF
  isInfinityTopos_lTopSheaves := h.isInfinityTopos_lTopSheaves
  preservesSmallColimits_lTopSheafRestriction := h.preservesSmallColimits_lTopSheafRestriction
  representable_of_universal_smallFibers := h.representable_of_universal_smallFibers
  isEtale_of_universal_smallFibers := h.isEtale_of_universal_smallFibers
  etale_isUniversal_and_smallFibers := fun e he ↦
    ⟨h.universal (nativeEtale e he), nativeSmall e he⟩
  yoneda_components_essentiallySmall := nativeComponents

end HigherToposTheory.EtaleGroupoidResolution

end

section
universe u
open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.GroupoidResolution
open HigherToposTheory.SimplicialObjectRestriction
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open scoped Simplicial

namespace HigherToposTheory.EtaleGroupoidResolution
open EtaleRepresentableUniversal
variable (hTopos : IsInfinityTopos.{u + 1, u + 2} (lTopSheaves.{u} : SSet.{u + 2}))
    (hColim : ∀ {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X),
      PresheafAmbient.PreservesSmallColimits.{u} (lTopSheafRestriction.{u} hX))
    (hRep : NativeEtaleRepresentability.{u})
    (hUniversal : ∀ {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})},
      IsRepresentableByEtaleMorphism α → IsUniversalLTopSheafMorphism α)

include hTopos hColim hRep hUniversal in
/-- Both uses of .25 in .15. For the second use, the target of the original
edge itself witnesses membership in the essential image. -/
private theorem nativeBoth : NativeInputs.{u} where
  isInfinityTopos_lTopSheaves := hTopos
  preservesSmallColimits_lTopSheafRestriction := hColim
  representable_of_universal_smallFibers := fun hU hS hT ↦
    essImage_source_nativeEmbedding_of_isRepresentableByEtaleMorphism (hRep hU hS hT)
  isEtale_of_universal_smallFibers := by
    intro v w e hU hS
    have h := hRep hU hS
      ⟨(SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1),
        ⟨Iso.refl _⟩⟩
    obtain ⟨_, _, π, _, hEt, hHom⟩ := exists_etale_projectionEdge_nativeEmbedding h
    exact reflectEtale e (projectionEdge π) hEt hHom
  universal := hUniversal

end HigherToposTheory.EtaleGroupoidResolution

end

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.GroupoidResolution
open HigherToposTheory.SimplicialObjectRestriction
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.RepresentableToposSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.EtaleGroupoidResolution

open EtaleRepresentableUniversal
open HigherToposTheory.LTopSheafSlicePullbackCharts
open HigherToposTheory.EtaleRepresentabilityAssembly

/-- The Yoneda embedding, restriction, and both applications of the étale
representability criterion used in the Čech resolution. -/
public noncomputable def etaleSheafInputs : EtaleSheafInputs.{u} := by
  have h := lemma_6_3_5_21.{u}
  have hColim : ∀ {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X),
      PresheafAmbient.PreservesSmallColimits.{u} (lTopSheafRestriction.{u} hX) := by
    intro X hX K _ q hq
    have : FunctorToTypes.Small.{u+1} K := fun d ↦
      Small.mk' ((equivShrink.{u} (K.obj d)).trans Equiv.ulift.{u+1,u}.symm)
    exact (h.2.2 X hX).1 q hq
  exact nativeInputs (nativeBoth h.1 hColim forResolution
    (fun {_} hα ↦ (universal_and_smallFibers_of_representableByEtaleMorphism hα).1))

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Lemma 6.3.5.15.** The comparison with a groupoid object is an
equivalence in degree zero and induces an equivalence of geometric realizations.
The augmented comparison restricts to the specified simplicial map. -/
public theorem lemma_6_3_5_15
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})) :
    ∃ (X' : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
      (α : Edge (functionSpaceVertexEquiv (simplexCategoryNerve.{u + 2}).op (rTopEt.{u} : SSet.{u + 2}) X)
                (functionSpaceVertexEquiv (simplexCategoryNerve.{u + 2}).op (rTopEt.{u} : SSet.{u + 2}) X')),
      IsGroupoidObject (X' ≫ rTopEt.{u}.ι) ∧
      IsGroupoidObject X' ∧
      IsIso (homMk (α.map (evalAtVertex (simplexOpVertex 0) (rTopEt.{u} : SSet.{u + 2})))) ∧
      (∀ (U_aug V_aug : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})),
        (hU_aug : IsGeometricRealization (X ≫ rTopEt.{u}.ι) U_aug) →
        (hV_aug : IsGeometricRealization (X' ≫ rTopEt.{u}.ι) V_aug) →
        ∃ (β : Edge (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u + 2}
                        (rTop.{u} : SSet.{u + 2}) U_aug)
                      (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u + 2}
                        (rTop.{u} : SSet.{u + 2}) V_aug)),
          (SSet.mapHomotopyCategory (forgetMap (rTop.{u} : SSet.{u + 2}))).map (homMk β) =
            eqToHom (by
              change SSet.HomotopyCategory.mk ((forgetMap _).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ U_aug)) =
                SSet.HomotopyCategory.mk (((ihom _).map rTopEt.{u}.ι).app (op ⦋0⦌)
                  (functionSpaceVertexEquiv _ _ X))
              dsimp only [forgetMap]
              rw [functionSpaceVertexEquiv_pre, ihom_map_functionSpaceVertexEquiv,
                ← AugmentedSimplicialObjectIn.forget_eq U_aug]
              exact congrArg SSet.HomotopyCategory.mk (congrArg (functionSpaceVertexEquiv _ _) hU_aug.1)) ≫
            (SSet.mapHomotopyCategory ((ihom (simplexCategoryNerve.{u + 2}).op).map rTopEt.{u}.ι)).map
              (homMk α) ≫
            eqToHom (by
              change SSet.HomotopyCategory.mk (((ihom _).map rTopEt.{u}.ι).app (op ⦋0⦌)
                  (functionSpaceVertexEquiv _ _ X')) =
                SSet.HomotopyCategory.mk ((forgetMap _).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ V_aug))
              dsimp only [forgetMap]
              rw [functionSpaceVertexEquiv_pre, ihom_map_functionSpaceVertexEquiv,
                ← AugmentedSimplicialObjectIn.forget_eq V_aug]
              exact congrArg SSet.HomotopyCategory.mk (congrArg (functionSpaceVertexEquiv _ _) hV_aug.1.symm)) ∧
          IsIso (homMk (β.map (evalAtVertex augmentedEmptyVertex.{u + 2} (rTop.{u} : SSet.{u + 2})))) ∧
          IsIso (homMk (β.map (evalAtVertex (augmentedSimplexVertex 0) (rTop.{u} : SSet.{u + 2}))))) :=
  exists_etaleGroupoidResolution etaleSheafInputs X

end HigherToposTheory.EtaleGroupoidResolution
