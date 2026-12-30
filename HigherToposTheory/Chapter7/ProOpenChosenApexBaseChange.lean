module

public import HigherToposTheory.Chapter7.ProOpenNestedCocones
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import all HigherToposTheory.Chapter7.ProOpenSmallerCoreComparison

/-! The apex of the smaller-core prism for the comparison of the three chosen units. -/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter

universe u

variable {X : Type (u + 1)} [TopologicalSpace X] [SpectralSpace X] [Small.{u} X]
variable (𝓕 : CompactOpenFilter X) (𝓖 : CompactOpenFilter 𝓕.core)

/-- The prism over the original outer unit has the chosen direct and iterated values as
apices. Its direct-to-iterated apex class followed by the comparison at `K` is the identity. -/
@[expose] def ChosenApexBaseChange
    (η : AdjunctionUnitTransformation (sheafPullback 𝓕.inclusion)
      (sheafDirectImage 𝓕.inclusion spaces.{u}))
    (α : SSet.Homotopy (sheafPullback 𝓕.inclusion ≫ sheafPullback 𝓖.inclusion)
      (sheafPullback (𝓕.nestedInclusion 𝓖))) : Prop :=
  ∀ (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (K : CompactOpen 𝓖.core),
    let J := nerve (𝓕.ambientNbhds 𝓖 K)ᵒᵖ
    let J' := nerve (𝓕.coreNbhds 𝓖 K)ᵒᵖ
    let t := simplicialRightConeFunctor.map (𝓕.neighborhoodTrace 𝓖 K)
    let A := (sheafPullback (𝓕.nestedInclusion 𝓖)).app (op ⦋0⦌) F
    let B := (sheafPullback 𝓕.inclusion ≫ sheafPullback 𝓖.inclusion).app (op ⦋0⦌) F
    let v := simplicialRightConeVertex J
    ∃ (q : simplicialRightCone J ⟶ spaces.{u}) (r : simplicialRightCone J' ⟶ spaces.{u})
      (H : SSet.Homotopy q (t ≫ r))
      (hq : q.app (op ⦋0⦌) v = sheafValue A K.1)
      (hr : (t ≫ r).app (op ⦋0⦌) v = sheafValue B K.1),
      IsColimitDiagram q ∧ IsColimitDiagram (t ≫ r) ∧
      (simplicialRightConeDiagram.app J ▷ Δ[1]) ≫ H.h =
        (𝓕.ambientNeighborhoodUnit 𝓖 η F K).h ∧
      homMk ((SliceClassification.homEdge H v).ofEq hq hr) ≫
        homMk (sheafValueMap (SliceClassification.homEdge α F) K.1) = 𝟙 _

set_option backward.isDefEq.respectTransparency false in
private theorem ambientNeighborhoodUnit_h
    (η : AdjunctionUnitTransformation (sheafPullback 𝓕.inclusion)
      (sheafDirectImage 𝓕.inclusion spaces.{u}))
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (K : CompactOpen 𝓖.core) :
    let j := nerveMap (posetSubIncl
      (fun U : CompactOpen X ↦ K ≤ 𝓖.trace (𝓕.trace U))) ≫ compactOpensInclusion X
    let base := (sheavesOfSpace X spaces.{u}).ι ≫ (MonoidalClosed.pre j).app spaces.{u}
    (𝓕.ambientNeighborhoodUnit 𝓖 η F K).h =
      uncurry (SSet.yonedaEquiv.symm ((η.component F).map base).edge) := by
  intro j base
  let i := (sheavesOfSpace X spaces.{u}).ι
  change (j ▷ (Δ[1] : SSet.{u + 1})) ≫
    uncurry (SSet.yonedaEquiv.symm ((η.component F).map i).edge) = _
  have h : SSet.yonedaEquiv.symm ((η.component F).map base).edge =
      SSet.yonedaEquiv.symm ((η.component F).map i).edge ≫ (MonoidalClosed.pre j).app spaces.{u} := by
    dsimp only [base, i]
    conv_lhs => rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← Category.assoc]
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  rw [h, MonoidalClosed.uncurry_pre_app]

/-- One comparison of the chosen pullbacks satisfies the three given unit laws and gives the
inverse apex class of the outer-unit prism at every compact open of the smaller core. -/
theorem exists_nestedPullbackComparison_chosenApex
    {η : AdjunctionUnitTransformation (sheafPullback 𝓕.inclusion)
      (sheafDirectImage 𝓕.inclusion spaces.{u})} (hη : η.IsUnit)
    {ζ : AdjunctionUnitTransformation (sheafPullback 𝓖.inclusion)
      (sheafDirectImage 𝓖.inclusion spaces.{u})} (hζ : ζ.IsUnit)
    {ε : AdjunctionUnitTransformation (sheafPullback (𝓕.nestedInclusion 𝓖))
      (sheafDirectImage (𝓕.nestedInclusion 𝓖) spaces.{u})} (hε : ε.IsUnit) :
    ∃ (θ : AdjunctionUnitTransformation
        (sheafPullback 𝓕.inclusion ≫ sheafPullback 𝓖.inclusion)
        (sheafDirectImage 𝓖.inclusion spaces.{u} ≫ sheafDirectImage 𝓕.inclusion spaces.{u}))
      (α : SSet.Homotopy (sheafPullback 𝓕.inclusion ≫ sheafPullback 𝓖.inclusion)
        (sheafPullback (𝓕.nestedInclusion 𝓖))),
      θ.IsUnit ∧ IsIso (natTransHom α) ∧
      (∀ F, IsIso (homMk (SliceClassification.homEdge α F))) ∧
      (∀ F, homMk (η.component F) ≫
        homMk ((ζ.component ((sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F)).map
          (sheafDirectImage 𝓕.inclusion spaces.{u})) = homMk (θ.component F)) ∧
      (∀ F, homMk ((θ.ofEqRight (𝓕.nestedDirectImage_eq 𝓖)).component F) ≫
        homMk ((SliceClassification.homEdge α F).map
          (sheafDirectImage (𝓕.nestedInclusion 𝓖) spaces.{u})) = homMk (ε.component F)) ∧
      𝓕.ChosenApexBaseChange 𝓖 η α := by
  obtain ⟨θ, α, hθ, hα, hαF, hcomp, hεF⟩ := 𝓕.exists_nestedPullbackComparison 𝓖 hη hζ hε
  refine ⟨θ, α, hθ, hα, hαF, hcomp, hεF, ?_⟩
  intro F K
  obtain ⟨q, r, hqa, hra, H, hq, hr, -, -, hH, ha⟩ :=
    𝓕.exists_chosenNestedApexCertificate 𝓖 F K η hη α (hαF F)
  exact ⟨q, r, H, hqa, hra, hq, (isColimitDiagram_restrict_iff
    (𝓕.isCofinal_traceNbhds 𝓖 K) r).1 hr,
    hH.trans (ambientNeighborhoodUnit_h 𝓕 𝓖 η F K).symm, ha⟩

end HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter
