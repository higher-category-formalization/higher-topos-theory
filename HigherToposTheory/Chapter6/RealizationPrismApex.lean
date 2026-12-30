module

public import HigherToposTheory.Chapter6.RealizationPrismSupply
public import HigherToposTheory.Chapter6.RealizationArrowVertex
public import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import all HigherToposTheory.Chapter4.PointedSectionSpaces
import all HigherToposTheory.Chapter6.PointedRealizationTransport
import all HigherToposTheory.Chapter6.NativeRealizationArrow
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter1.SingularWeakEquivalences

/-!
# Comparing the strict prism colimit with the original augmentation

For [HTT Lemma 6.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=697),
form the strict arrow on the restriction of an arbitrary cone of arrows.
Its colimit is compared to the actual apex edge by inverting the *terminal*
inclusion into the pointed prism total. The initial inclusion is the map we
are comparing, and need not be a weak equivalence.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RealizationConnectivity.PrismSupply

local notation "P" => pointedSpacesProjection
local notation "L" => toKanHomotopyCategory

variable {K : SSet.{u+1}}

/-- Smallness in the pullback order used by `pointedTotalMap`. -/
theorem smallTotal [hK : FunctorToTypes.Small.{u} K] (q : K ⟶ spaces.{u}) :
    FunctorToTypes.Small.{u} (pullback P q) := by
  intro d
  let : Small.{u} ((pullback q P).obj d) := @small_pointedSpacesPullback_degree _ q d (hK d)
  exact small_of_injective ((pullbackSymmetry P q).app d).toEquiv.injective

theorem smallCylinder [FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} (K ⊗ (Δ[1] : SSet.{u+1})) := small_tensor_stdSimplex K 1

attribute [local instance] smallTotal smallCylinder

variable (e : K ≅ Base.{u}) (b : K ⟶ (ihom Δ[1]).obj spaces.{u})

private def transportIso (q r : K ⟶ spaces.{u}) (H : K ⊗ Δ[1] ⟶ spaces.{u})
    (h₀ : SSet.ι₀ ≫ H = q) (h₁ : SSet.ι₁ ≫ H = r) (hb : H = prism b) :
    Arrow.mk (pointedPrismTransport q r H h₀ h₁) ≅ Arrow.mk ((L).map (inclusion P b)) := by
  subst H q r
  have := terminalIso (SSet.ι₁ ≫ prism b) (prism b) rfl
  exact Arrow.isoMk (Iso.refl _) (asIso ((L).map (pointedTotalMap _ (prism b) SSet.ι₁ rfl)))
    ((Category.id_comp _).trans (transport_fac _ _ (prism b) rfl rfl).symm)

variable [FunctorToTypes.Small.{u} K]

/-- The same comparison on both legs of the shrunken strict diagram. -/
def liftColimitIso :
    Arrow.mk ((SSet.uliftFunctor.{u+1,u}).map (colimMap (arrow P e b))) ≅ Arrow.mk (inclusion P b) := by
  let i : Arrow.mk (colimMap (arrow P e b)) ≅
      Arrow.mk (FunctorToTypes.shrinkMap.{u} (inclusion P b)) :=
    Arrow.isoMk (colimitIso (start P e b)) (colimitIso (total P e b)) (colimMap_arrow P e b).symm
  let j : Arrow.mk ((SSet.uliftFunctor.{u+1,u}).map (FunctorToTypes.shrinkMap.{u} (inclusion P b))) ≅
      Arrow.mk (inclusion P b) :=
    Arrow.isoMk (simplicialShrinkLiftIsoMax.{u,u+1} (pullback P (source b)))
      (simplicialShrinkLiftIsoMax.{u,u+1} (pullback P (prism b)))
      (simplicialShrinkLiftIsoMax_naturality.{u,u+1} (inclusion P b)).symm
  exact (SSet.uliftFunctor.{u+1,u}).mapArrow.mapIso i ≪≫ j

private def replacementIso {X Y : SSet.{u}} (f : X ⟶ Y) :
    Arrow.mk ((L).map ((SSet.uliftFunctor.{u+1,u}).map f)) ≅ Arrow.mk ((L).map ((SSet.uliftFunctor.{u+1,u}).map (kanReplacementFunctor.map f))) := by
  let η : 𝟭 SSet.{u} ⟶ kanReplacementFunctor := cgGeometricRealizationAdjunction.unit
  have hu (Z : SSet.{u}) : IsIso ((L).map ((SSet.uliftFunctor.{u+1,u}).map (η.app Z))) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2
        (cgGeometricRealization_unit_weakEquivalence Z))
  refine Arrow.isoMk (asIso ((L).map ((SSet.uliftFunctor.{u+1,u}).map (η.app X))))
    (asIso ((L).map ((SSet.uliftFunctor.{u+1,u}).map (η.app Y)))) ?_
  simp only [Arrow.mk_hom, asIso_hom, ← Functor.map_comp, ← η.naturality, Functor.id_map]

attribute [local instance] kanReplacementFunctor_kanComplex

/-- For an actual augmented transformation, the strict arrow depends only on
its unaugmented restriction. The edge being compared is the literal apex. -/
theorem areHomotopic_apex_colimMap
    (α : simplicialRightCone K ⟶ (ihom Δ[1]).obj spaces.{u})
    (h₀ : IsColimitDiagram (α ≫ arrowEndpoint _ 0))
    (h₁ : IsColimitDiagram (α ≫ arrowEndpoint _ 1)) :
    AreHomotopic (SSet.yonedaEquiv.symm (arrowVertexEdge (colimitConeApex (K := K) α)).edge)
      (SSet.yonedaEquiv.symm (spacesEdge (kanReplacementFunctor.map
        (colimMap (arrow P e (simplicialRightConeDiagram.app K ≫ α))))).edge) := by
  obtain ⟨f, hf, h⟩ := exists_apexSide α
  rw [h]
  let c := α ≫ arrowEndpoint _ 0
  let d := α ≫ arrowEndpoint _ 1
  let i := simplicialRightConeDiagram.app K
  let a := i ≫ α
  let g := colimMap (arrow P e a)
  have hb : (i ▷ Δ[1]) ≫ conePrism α = prism a := by
    rw [conePrism, prism, BraidedCategory.braiding_naturality_left_assoc, uncurry_natural_left]
  let j : Arrow.mk ((L).map ((SSet.uliftFunctor.{u+1,u}).map f)) ≅
      Arrow.mk (pointedBaseTransport c d (conePrism α) (conePrism_zero α) (conePrism_one α)) :=
    Arrow.isoMk (pointedColimitApexTotalIso c h₀) (pointedColimitApexTotalIso d h₁)
      (pointedColimitApexTotalIso_transport c d (conePrism α) (conePrism_zero α)
        (conePrism_one α) h₀ h₁ f hf)
  let k := transportIso a (i ≫ c) (i ≫ d) ((i ▷ Δ[1]) ≫ conePrism α)
    (by rw [SSet.ι₀_comp_assoc, conePrism_zero]) (by rw [SSet.ι₁_comp_assoc, conePrism_one]) hb
  let s := j ≪≫ k ≪≫ ((L).mapArrow.mapIso (liftColimitIso e a)).symm ≪≫ replacementIso g
  exact @descend _ _ _ _ (coneKan c).property (coneKan d).property
    (kanReplacementFunctor_kanComplex _) (kanReplacementFunctor_kanComplex _) f
    (kanReplacementFunctor.map g) (Arrow.leftFunc.mapIso s) (Arrow.rightFunc.mapIso s) (Arrow.w s.hom)

end HigherToposTheory.RealizationConnectivity.PrismSupply
