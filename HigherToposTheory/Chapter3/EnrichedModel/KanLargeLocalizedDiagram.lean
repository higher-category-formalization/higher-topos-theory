module

public import HigherToposTheory.Chapter3.EnrichedModel.LargeLocalizedDiagram
public import HigherToposTheory.Chapter3.EnrichedModel.KanUniverseLiftHomotopyLimits
public import HigherToposTheory.Chapter3.EnrichedModel.KanSmallStabilityCardinal

/-!
# Unconditional universe-enlarged HTT Corollary A.3.6.18 for Kan–Quillen simplicial categories

[HTT Corollary A.3.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=923), April 9, 2017,
printed p. 905; Hub `#3707`.

Building on PR `#2161` (`LocalizedChunkLimits`), `UnconditionalChunkLimits` (closing Gap 1 by
dropping the cofibrancy hypothesis on `C_a`), and `LargeLocalizedDiagram` (closing Gap 2 for
arbitrary excellent `S` relative to a universe-enlarging strong monoidal functor `J : S ⥤ S'`),
this module combines:

* `changeBaseLift_ssetULift_preservesHomotopyLimit_topCone` (`KanUniverseLiftHomotopyLimits`):
  `ssetChangeBaseLift.{u, u + 1} : Cat_{SSet.{u}} ⥤ Cat_{SSet.{u + 1}}` unconditionally preserves
  `u`-small homotopy limit cones at `⊤`;
* `exists_small_stabilityCardinal_kanEnrichedCat` (`KanSmallStabilityCardinal`):
  homotopy limit cones in `Aᵒᵖ ⥤ Cat_{SSet.{u + 1}}` unconditionally admit a `u`-small regular
  stability cardinal `κ_stab : Cardinal.{u}`;

to obtain the completely unconditional universe-enlarged printed form of HTT Corollary A.3.6.18
for the Kan–Quillen model structure `SSet.{u}` enlarged along
`SSet.uliftFunctor.{u + 1, u} : SSet.{u} ⥤ SSet.{u + 1}` (`kanLargeLocalizedDiagram_isHomotopyLimit`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty Opposite SSet
open HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.WeakExponentialLimit

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe u a

attribute [local instance] enrichedCategory kanQuillenModelCategory
  kanQuillen_isMonoidalModelCategory isMonoidal_weakEquivalences_kan

set_option backward.isDefEq.respectTransparency false

/-- **HTT Corollary A.3.6.18 (unconditional universe-enlarged Kan–Quillen form, printed p. 905).**
Let `𝒜` be a `u`-combinatorial simplicial model category (with `Small.{u + 1} 𝒜`), let `A : Type u`
be a poset with top element `⊤`, and let `C : A ⥤ Cat_{SSet.{u}}` be any diagram exhibiting `C(⊤)`
as a homotopy colimit of `C|_{A \ {⊤}}` (with no cofibrancy assumption on the values `C(a)`).

Then, enlarging along `SSet.uliftFunctor.{u + 1, u} : SSet.{u} ⥤ SSet.{u + 1}`, the large
localized diagram
`a ↦ (J_!(𝒜_f^{C(a)}))[(W_a)⁻¹]` in `Aᵒᵖ ⥤ Cat_{SSet.{u + 1}}`
is unconditionally a homotopy limit diagram at `⊤` (`IsHomotopyLimit (topCone ...)`). -/
theorem kanLargeLocalizedDiagram_isHomotopyLimit
    (𝒜 : Type a) [Category.{u} 𝒜] [EnrichedOrdinaryCategory SSet.{u} 𝒜] [ModelCategory 𝒜]
    [Small.{u + 1} 𝒜]
    (hA : IsCombinatorialModelCategory.{u} 𝒜) (hAe : IsEnrichedModelCategory SSet.{u} 𝒜)
    {A : Type u} [PartialOrder A] [OrderTop A] (C : A ⥤ EnrichedCat.{u, u + 1, u} SSet.{u})
    [∀ a, ModelCategory (EnrichedFunctorCategory SSet.{u} (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel SSet.{u} (C.obj a) 𝒜)
    {E : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (i : walkingArrow (𝟙_ SSet.{u}) ⟶ E) (e : E ⟶ walkingIsomorphism SSet.{u})
    (he : i ≫ e = walkingArrowToIsomorphism SSet.{u})
    (hi : letI := isExcellentModelCategory_kan.{u}.enrichedModel; Cofibration i)
    (hwe : letI := isExcellentModelCategory_kan.{u}.enrichedModel; WeakEquivalence e)
    (hb : letI := isExcellentModelCategory_kan.{u}.enrichedModel
      letI := isExcellentModelCategory_kan.{u}.hasColimitsOfSize_enrichedCat
      IsHomotopyColimit (topCocone C)) :
    letI := isExcellentModelCategory_kan.{u + 1}.enrichedModel
    letI := isExcellentModelCategory_kan.{u + 1}.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable
      (C := EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1})
    letI : HasLimitsOfSize.{u, u} (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :=
      hasLimitsOfSizeShrink.{u, u, u + 1, u + 1} _
    letI := isExcellentModelCategory_kan.{u + 1}.hasColimitsOfSize_enrichedCat
    letI : PreservesColimitsOfSize.{u, u} SSet.uliftFunctor.{u + 1, u} :=
      preservesColimits_ssetULift.{u, u + 1}
    letI : PreservesColimitsOfSize.{0, 0} SSet.uliftFunctor.{u + 1, u} :=
      preservesSmallestColimits_of_preservesColimits SSet.uliftFunctor.{u + 1, u}
    IsHomotopyLimit (topCone (largeLocalizedDiagram.{u, u + 1}
      SSet.uliftFunctor.{u + 1, u} hAe C hP
      (liftLocalizationInterval.{u, u + 1} SSet.uliftFunctor.{u + 1, u} i))) := by
  have : PreservesColimitsOfSize.{u, u} SSet.uliftFunctor.{u + 1, u} :=
    preservesColimits_ssetULift.{u, u + 1}
  exact isExcellentModelCategory_kan.{u}.largeLocalizedDiagram_isHomotopyLimit
    isExcellentModelCategory_kan.{u + 1}
    SSet.uliftFunctor.{u + 1, u} 𝒜 hA hAe C hP i e he hi hwe hb
    changeBaseLift_ssetULift_preservesHomotopyLimit_topCone
    exists_small_stabilityCardinal_kanEnrichedCat

end

end HigherToposTheory.EnrichedModel
