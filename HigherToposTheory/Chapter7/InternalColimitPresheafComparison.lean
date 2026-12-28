module

public import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter6.AlgebraicMorphismCategories
import all HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import all HigherToposTheory.Chapter5.FilteredSpaceColimits

/-!
# Filtered colimit comparisons on a presheaf presentation

The evaluations in a presheaf presentation may use different filtered
indices. A coherent family of space-valued colimit cones at each evaluation
suffices when its stages preserve finite limits and its apex is the specified
evaluation of the same presheaf-valued functor.

This supplies the pointwise finite-limit check in Martini–Wolf,
[Presentability and topoi in internal higher category theory,
Proposition 2.2.3.6](https://arxiv.org/html/2209.05103#S2.SS2.SSS3.Thm6).
The comparison with the internal left-fibration realization supplies the
coherent cone families and their natural apex comparisons.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

open FunctorFilteredColimits

/-- A coherent filtered family of space-valued colimit cones with prescribed
apex functor. Each individual stage preserves finite limits. -/
structure FilteredSpaceColimitConeFamily {D : SSet.{u + 1}} (f : D ⟶ spaces.{u}) where
  shape : SSet.{u + 1}
  small : FunctorToTypes.Small.{u} shape
  filtered : IsFiltered shape
  family : simplicialRightCone shape ⟶ functorSimplicialSet D spaces.{u}
  pointwise_colimit : ∀ d : D _⦋0⦌, IsColimitDiagram (family ≫ evalAtVertex d spaces.{u})
  stage_leftExact : ∀ k : shape _⦋0⦌, IsLeftExact
    ((functionSpaceVertexEquiv D spaces.{u}).symm
      ((simplicialRightConeDiagram.app shape ≫ family).app (op ⦋0⦌) k))
  apex_comparison : AreHomotopic f
    ((functionSpaceVertexEquiv D spaces.{u}).symm (colimitConeApex family))

set_option backward.isDefEq.respectTransparency false in
/-- Transposing the actual base diagram gives a left exact functor into the
external functor category. Its evaluation at each index is the specified
stage, and its colimit is naturally equivalent to the prescribed apex. -/
theorem FilteredSpaceColimitConeFamily.exists_comparison {D : SSet.{u + 1}} [D.Quasicategory]
    {f : D ⟶ spaces.{u}} (hD : AdmitsFiniteColimits D.op)
    (P : FilteredSpaceColimitConeFamily f) :
    letI := P.small
    ∃ e : D ⟶ functorSimplicialSet P.shape spaces.{u},
      (∀ k, e ≫ evalAtVertex k spaces.{u} = (functionSpaceVertexEquiv D spaces.{u}).symm
        ((simplicialRightConeDiagram.app P.shape ≫ P.family).app (op ⦋0⦌) k)) ∧
      IsLeftExact e ∧ AreHomotopic f (e ≫ spaceColimitFunctor P.shape) := by
  let := P.small
  let : (functorSimplicialSet P.shape spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let e := transposeFamily (simplicialRightConeDiagram.app P.shape ≫ P.family)
  have he (k : P.shape _⦋0⦌) :
      e ≫ evalAtVertex k spaces.{u} = (functionSpaceVertexEquiv D spaces.{u}).symm
        ((simplicialRightConeDiagram.app P.shape ≫ P.family).app (op ⦋0⦌) k) :=
    transposeFamily_apply _ k
  refine ⟨e, he, ?_, ?_⟩
  · refine (isLeftExact_iff_preservesFiniteLimitDiagrams hD _).2 fun K hK c hc ↦ ?_
    refine limitDiagram_of_pointwise (c ≫ e) fun k ↦ ?_
    rw [Category.assoc, he]
    exact (P.stage_leftExact k).isLimitDiagram_postcomp hK hc
  · have h := areHomotopic_apex_transpose (spaceColimitDiagramSection_restriction P.shape)
      P.family P.pointwise_colimit
    refine P.apex_comparison.trans ?_
    exact (congrArg (fun colim ↦ AreHomotopic
      ((functionSpaceVertexEquiv D spaces.{u}).symm (colimitConeApex P.family)) (e ≫ colim))
      (colimitFunctorFromSection_spaceColimitDiagramSection P.shape)).mp h

/-- Filtered colimits in spaces give left exactness of the prescribed apex
of an actual coherent family. -/
theorem FilteredSpaceColimitConeFamily.isLeftExact {D : SSet.{u + 1}} [D.Quasicategory]
    {f : D ⟶ spaces.{u}} (hD : AdmitsFiniteColimits D.op)
    (P : FilteredSpaceColimitConeFamily f) : IsLeftExact f := by
  let := P.small
  obtain ⟨e, _, he, h⟩ := P.exists_comparison hD
  have hcol := (spacesLeftExactColimit P.shape P.filtered).leftExact
  rw [colimitFunctorFromSection_spacesLeftExactColimit] at hcol
  exact IsLeftExact.of_homotopic (he.comp hcol) h.symm

set_option backward.isDefEq.respectTransparency false in
/-- The coherent pointwise comparison implies left exactness of the actual
presheaf-valued functor. The external filtered shape can vary by site vertex. -/
theorem isLeftExact_presheaf_of_filteredSpaceColimitConeFamilies
    {S D : SSet.{u + 1}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) (f : D ⟶ functorSimplicialSet S spaces.{u})
    (P : ∀ s : S _⦋0⦌, FilteredSpaceColimitConeFamily (f ≫ evalAtVertex s spaces.{u})) :
    IsLeftExact f := by
  let : (functorSimplicialSet S spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams hD _).2 fun K hK c hc ↦ ?_
  let : K.Finite := hK
  refine limitDiagram_of_pointwise (c ≫ f) fun s ↦ ?_
  simpa only [Category.assoc] using ((P s).isLeftExact hD).isLimitDiagram_postcomp hK hc

/-- The localization formula for the actual colimit follows from the two
colimit adjunctions and the diagonal comparison. On the diagram side the
inclusion is fully faithful. -/
theorem areHomotopic_colimit_of_localization_diagonalComparison
    {P D E Y : SSet.{u + 1}} [P.Quasicategory] [D.Quasicategory]
    [E.Quasicategory] [Y.Quasicategory]
    {f : D ⟶ P} {δP : P ⟶ D} {i : E ⟶ D} {L : P ⟶ Y} {R : Y ⟶ P}
    {g : E ⟶ Y} {δY : Y ⟶ E}
    (hf : IsQuasicategoryLeftAdjoint f δP) (hi : SimplicialMap.IsFullyFaithful i)
    (hL : IsQuasicategoryLeftAdjoint L R) (hg : IsQuasicategoryLeftAdjoint g δY)
    (hδ : AreHomotopic (δY ≫ i) (R ≫ δP)) :
    AreHomotopic g (i ≫ f ≫ L) := by
  have hF : AreHomotopic (i ≫ (f ≫ L)) ((i ≫ f ≫ L) ≫ 𝟙 Y) := by
    simpa only [Category.comp_id] using AreHomotopic.refl (i ≫ f ≫ L)
  have hG : AreHomotopic ((𝟙 Y) ≫ (R ≫ δP)) (δY ≫ i) := by
    simpa only [Category.id_comp] using hδ.symm
  have hId := ((SimplicialMap.isGeometricEquivalence_iff (𝟙 Y)).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso (𝟙 Y))).1
  have hComp := isQuasicategoryLeftAdjoint_comp f L δP R hf hL
  have hA := isQuasicategoryLeftAdjoint_of_fullyFaithful hi hId hComp hF hG
  exact hg.areHomotopic_leftAdjoint_of_universe hA

/-- The actual localized colimit preserves finite limits if the presheaf
colimit has the coherent filtered comparison at each site vertex and the
actual diagonals agree along the localization. -/
theorem isLeftExact_of_localizedFilteredSpaceColimitConeFamilies
    {S D E Y : SSet.{u + 1}} [D.Quasicategory] [E.Quasicategory] [Y.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) (f : D ⟶ functorSimplicialSet S spaces.{u})
    (P : ∀ s : S _⦋0⦌, FilteredSpaceColimitConeFamily (f ≫ evalAtVertex s spaces.{u}))
    {i : E ⟶ D} {L : functorSimplicialSet S spaces.{u} ⟶ Y}
    {R : Y ⟶ functorSimplicialSet S spaces.{u}}
    {δP : functorSimplicialSet S spaces.{u} ⟶ D} {g : E ⟶ Y} {δY : Y ⟶ E}
    (hf : IsQuasicategoryLeftAdjoint f δP) (hi : SimplicialMap.IsFullyFaithful i)
    (hiLex : IsLeftExact i) (hL : IsQuasicategoryLeftAdjoint L R) (hLLex : IsLeftExact L)
    (hg : IsQuasicategoryLeftAdjoint g δY)
    (hδ : AreHomotopic (δY ≫ i) (R ≫ δP)) : IsLeftExact g := by
  let : (functorSimplicialSet S spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  exact IsLeftExact.of_homotopic
    (hiLex.comp ((isLeftExact_presheaf_of_filteredSpaceColimitConeFamilies hD f P).comp hLLex))
    (areHomotopic_colimit_of_localization_diagonalComparison hf hi hL hg hδ).symm

end HigherToposTheory
