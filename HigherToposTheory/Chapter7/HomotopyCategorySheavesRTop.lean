module

public import HigherToposTheory.Chapter7.HomotopyCategorySheavesPullback
public import HigherToposTheory.Chapter6.RTopPullbacks.CoherentNerve
public import HigherToposTheory.Chapter6.LocalicSheafEquivalence
public import HigherToposTheory.Chapter7.InfinityToposPoints

import HigherToposTheory.Chapter6.TopologicalLocalizations.TopologyCorrespondence
import HigherToposTheory.Chapter7.OrdinaryNerveFilteredColimits
import HigherToposTheory.Chapter7.ProductWedgeComparison
import HigherToposTheory.Chapter6.NToposGeometricMorphisms
import HigherToposTheory.Chapter6.LocalicLeftRestrictionInputs
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos

/-!
# The sheaf pullback over the homotopy category in RTop

For [HTT Remark 7.2.1.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=741),
April 2017, p. 723, the square of sheaves and presheaves on C and N(hC)
is a pullback in the ∞-category of ∞-topoi. The direct images along the
horizontal arrows are the two sheaf inclusions. The lower inclusion induces
a Kan fibration on the cores of geometric morphisms.

The 1-localicity conclusion for the lower two ∞-topoi requires an extra
hypothesis here. We prove it when hC has finite limits. See Hub #3851
for the problem with the unrestricted statement.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open HigherToposTheory.ClosedComplementSubtopos (IsGeometricMorphism geometricMorphisms)
open HigherToposTheory.SiteSheaves HigherToposTheory.CoveringSievePlus
open HigherToposTheory.ProperGeometricMorphisms (rTop geometricMorphismCore)
open HigherToposTheory.RTopPullbacks (RTopStrict geometricMorphismCorePostcomp)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.HomotopyCategorySheaves

variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

/-- Proposition 6.2.2.7 in the form required by the geometric-morphism comparison. -/
theorem sheafTopos : IsSheafTopos J :=
  ⟨isInfinityTopos_sheavesOnSite J, isGeometricPushforward_sheavesOnSite_ι J⟩

/-- Postcomposition with a geometric isofibration is an isofibration on geometric
morphisms. Both the subcategory of direct images and the restriction to it
are taken in the actual simplicial functor category. -/
theorem quasicategoryIsofibrations_directImagePostcomp {X Y Z : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory] {f : X ⟶ Y}
    (hf : IsGeometricMorphism f) (h : quasicategoryIsofibrations f) :
    quasicategoryIsofibrations (directImagePostcomp Z hf) := by
  apply quasicategoryIsofibrations_of_comp_mono _ (geometricMorphisms Z Y).ι
  rw [directImagePostcomp_ι]
  have hv : quasicategoryIsofibrations ((ihom Z).map f) :=
    quasicategoryIsofibrations_leibnizCotensor h
      (Functor.PullbackObjObj.ofIsInitial internalHom (initial.to Z) f initialIsInitial)
  let : ((ihom Z).obj X).Quasicategory := functorSimplicialSet_quasicategory Z X
  have hx := NToposGeometricMorphisms.isClosedUnderIsomorphisms_funGeometric_property Z X
  exact quasicategoryIsofibrations.comp_mem _ _
    (quasicategoryIsofibrations_fullSubcategory_ι _) hv

/-- Postcomposition with the original sheaf inclusion is an isofibration. -/
theorem quasicategoryIsofibrations_sheafPostcomp {T : SSet.{u + 1}}
    (hT : IsInfinityTopos.{u, u + 1} T) :
    quasicategoryIsofibrations (directImagePostcomp T (sheafTopos J).isGeometricMorphism_ι) := by
  let : T.Quasicategory := hT.quasicategory
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  let : (sheavesOnSite J : SSet.{u + 1}).Quasicategory := (sheafTopos J).isInfinityTopos.quasicategory
  apply quasicategoryIsofibrations_directImagePostcomp
  rw [← siteSheaves_eq_sheavesOnSite J]
  exact quasicategoryIsofibrations_fullSubcategory_ι _

variable {R : presheaves C ⟶ presheaves (nerve C.HomotopyCategory)}
  (hR : IsQuasicategoryLeftAdjoint (restrict (toNerve C)) R)

/-- The square on the actual Kan complexes of geometric morphisms is cartesian. -/
theorem isPullback_geometricMorphismCore_sheavesOnSite {T : SSet.{u + 1}}
    (hT : IsInfinityTopos.{u, u + 1} T) :
    IsPullback
      (geometricMorphismCorePostcomp T (isGeometricMorphism_siteDirectImage
        (sheafTopos J) (sheafTopos (nerveTopology J)) hR))
      (geometricMorphismCorePostcomp T (sheafTopos J).isGeometricMorphism_ι)
      (geometricMorphismCorePostcomp T (sheafTopos (nerveTopology J)).isGeometricMorphism_ι)
      (geometricMorphismCorePostcomp T (isGeometricMorphism_of_restrict hR)) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  let : (presheaves (nerve C.HomotopyCategory)).Quasicategory :=
    functorSimplicialSet_quasicategory _ spaces
  let : (geometricMorphisms T (presheaves C) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (geometricMorphisms T (presheaves (nerve C.HomotopyCategory)) :
      SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  exact (isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations
    (isPullback_geometricMorphisms_sheavesOnSite
      (sheafTopos J) (sheafTopos (nerveTopology J)) hR hT)
    (quasicategoryIsofibrations_sheafPostcomp (nerveTopology J) hT)).flip


/-- The two lower corners of the square are 1-localic provided hC has finite
limits. The proof uses the finite-limit hypothesis for *both* corners. -/
theorem isLocalic_nerve_corners [HasFiniteLimits C.HomotopyCategory] :
    IsLocalic.{u, u + 1} 1 (sheavesOnSite (nerveTopology J) : SSet.{u + 1}) ∧
    IsLocalic.{u, u + 1} 1 (presheaves (nerve C.HomotopyCategory)) := by
  let N := nerve C.HomotopyCategory
  have hN : IsNCategory (↑(1 : ℕ)) N := isNCategory_one_nerve _
  have hfin : AdmitsFiniteColimits N.op :=
    FunctorFilteredColimits.admitsFiniteColimits_op_nerve
  refine ⟨isLocalic_sheavesOnSite hN hfin _, ?_⟩
  have hP : IsLocalic.{u, u + 1} 1 (PresheafAmbient.presheaves.{u, u + 1} N) :=
    ⟨InfinityToposIsSemitopos.isInfinityTopos_presheaves N,
      localicRestrictionEquivalence 1 N hN hfin⟩
  let e : PresheafAmbient.presheaves.{u, u + 1} N ≅ presheaves N :=
    uliftFunctorSelfIso.{u + 1} _
  let : (presheaves N).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  exact hP.of_categoricalEquivalences (categoricalEquivalences.of_isIso e.hom)

/-- The presheaf vertex of the square in the coherent nerve model. -/
abbrev presheafVertex (A : SSet.{u}) [A.Quasicategory] : RTopStrict.{u} :=
  RTopStrict.of (isInfinityTopos_of_iso_presheaves (Iso.refl (presheaves A)))

/-- The sheaf vertex of the square in the coherent nerve model. -/
abbrev sheafVertex : RTopStrict.{u} := RTopStrict.of (sheafTopos J).isInfinityTopos

/-- The canonical commutative square, with the original inclusions and right
adjoint to restriction along C → N(hC). -/
def siteSquare : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (rTop.{u} : SSet.{u + 2}) :=
  RTopPullbacks.rTopSquare
    (W := sheafVertex J) (X := sheafVertex (nerveTopology J))
    (Y := presheafVertex C) (Z := presheafVertex (nerve C.HomotopyCategory))
    (isGeometricMorphism_siteDirectImage (sheafTopos J) (sheafTopos (nerveTopology J)) hR)
    (sheafTopos J).isGeometricMorphism_ι (sheafTopos (nerveTopology J)).isGeometricMorphism_ι
    (isGeometricMorphism_of_restrict hR) (Subcomplex.lift_ι _ _)

/-- **HTT Remark 7.2.1.16, pullback assertion.** For any right adjoint to
restriction along the unit C → N(hC), the canonical square is a pullback in RTop. -/
theorem isPullbackSquare_siteSquare : IsPullbackSquare (siteSquare J hR) := by
  unfold siteSquare
  apply RTopPullbacks.isPullbackSquare_rTopSquare
  · intro T hT
    let : (presheaves (nerve C.HomotopyCategory)).Quasicategory :=
      functorSimplicialSet_quasicategory _ spaces
    let : (geometricMorphisms T (presheaves (nerve C.HomotopyCategory)) :
        SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    have hf := fibration_equivalenceCoreMap_of_quasicategoryIsofibrations _
      (quasicategoryIsofibrations_sheafPostcomp (nerveTopology J) hT)
    exact hf
  · intro T hT
    have pb := isPullback_geometricMorphismCore_sheavesOnSite J hR hT
    have he := hasSimplicialHomotopyInverse_of_isIso pb.isoPullback.hom
    exact ⟨pb.isoPullback.hom, he,
      pb.isoPullback_hom_fst, pb.isoPullback_hom_snd⟩

/-- The four sides in the order left, top, bottom, right. The top and bottom
are the original inclusions of sheaves into presheaves. -/
theorem siteSquare_sides :
    IsSquareWithSides (siteSquare J hR)
      (RTopPullbacks.rTopEdge (X := sheafVertex J) (Y := sheafVertex (nerveTopology J))
        (isGeometricMorphism_siteDirectImage (sheafTopos J) (sheafTopos (nerveTopology J)) hR))
      (RTopPullbacks.rTopEdge (X := sheafVertex J) (Y := presheafVertex C)
        (sheafTopos J).isGeometricMorphism_ι)
      (RTopPullbacks.rTopEdge (X := sheafVertex (nerveTopology J))
        (Y := presheafVertex (nerve C.HomotopyCategory))
        (sheafTopos (nerveTopology J)).isGeometricMorphism_ι)
      (RTopPullbacks.rTopEdge (X := presheafVertex C)
        (Y := presheafVertex (nerve C.HomotopyCategory)) (isGeometricMorphism_of_restrict hR)) :=
  RTopPullbacks.isSquareWithSides_rTopSquare
    (W := sheafVertex J) (X := sheafVertex (nerveTopology J))
    (Y := presheafVertex C) (Z := presheafVertex (nerve C.HomotopyCategory))
    _ _ _ _ (Subcomplex.lift_ι _ _)

/-- The pullback exists for every small site. Its right edge is computed by
pointwise right Kan extension along the opposite of C → N(hC). -/
theorem exists_isPullbackSquare_siteSquare :
    ∃ (R : presheaves C ⟶ presheaves (nerve C.HomotopyCategory))
      (hR : IsQuasicategoryLeftAdjoint (restrict (toNerve C)) R),
      IsPointwiseRightExtensionFunctor
        ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map (toNerve C))) R ∧
        IsPullbackSquare (siteSquare J hR) := by
  obtain ⟨R, hR, hkan⟩ := exists_restrict_rightAdjoint (toNerve C)
  exact ⟨R, hR, hkan, isPullbackSquare_siteSquare J hR⟩

end HigherToposTheory.HomotopyCategorySheaves

end
