module

public import HigherToposTheory.Chapter5.ColimitDiagramRestriction
public import HigherToposTheory.Chapter1.SimplicialCones

import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter5.LiteralColimitPreservingPresentability
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter2.CartesianMappingFibers
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import all HigherToposTheory.Chapter5.ColimitDiagramRestriction
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Restriction of colimit diagrams is a trivial Kan fibration

In [HTT §5.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=411),
April 2017, p. 393, after Definition 5.3.3.1, the colimit functor
`Fun(K, C) → C` of a κ-closed ∞-category `C` and a κ-small simplicial set `K`
is defined by choosing a section of the restriction from the full subcategory
of `Fun(K▹, C)` on the colimit diagrams to `Fun(K, C)`, which the source calls
a trivial fibration and refers to Proposition 4.3.2.15.

Here `K` is an arbitrary simplicial set, while the Book form of 4.3.2.15
(`PointwiseKanExtension.trivialKanFibrations_pointwiseRestriction`) asks for a
quasicategory as the base. The restriction is therefore treated directly: it
is a categorical fibration, as the inclusion of a full subcategory closed
under equivalence followed by restriction along the monomorphism `K ⟶ K▹`,
and it is a categorical equivalence by
`categoricalEquivalences_colimitDiagramRestriction`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

variable {K C : SSet.{u}}

/-- Colimit diagrams are closed under equivalence in `Fun(K▹, C)`. -/
instance isClosedUnderIsomorphisms_isColimitDiagram [C.Quasicategory] :
    ObjectProperty.IsClosedUnderIsomorphisms
      (fun c : (functorSimplicialSet (simplicialJoin K (Δ[0] : SSet.{u})) C).HomotopyCategory ↦
        IsColimitDiagram (functorSimplicialSetVertexEquiv _ _
          (SSet.HomotopyCategory.objEquiv c))) where
  of_iso {c c'} e hc := by
    refine (isColimitDiagram_iff_of_areHomotopic (K := K) (C := C) ⟨?_⟩).1 hc
    change SSet.HomotopyCategory.objEquiv.symm
        ((functorSimplicialSetVertexEquiv _ C).symm
          (functorSimplicialSetVertexEquiv _ C (SSet.HomotopyCategory.objEquiv c))) ≅
      SSet.HomotopyCategory.objEquiv.symm
        ((functorSimplicialSetVertexEquiv _ C).symm
          (functorSimplicialSetVertexEquiv _ C (SSet.HomotopyCategory.objEquiv c')))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    exact e

/-- The inclusion of the colimit diagrams into `Fun(K▹, C)` is a categorical fibration. -/
theorem categoricalFibrations_colimitDiagrams_ι [C.Quasicategory] :
    categoricalFibrations (colimitDiagrams K C).ι := by
  let : (functorSimplicialSet (simplicialJoin K (Δ[0] : SSet.{u})) C).Quasicategory :=
    functorSimplicialSet_quasicategory _ C
  unfold colimitDiagrams
  exact categoricalFibrations_fullSubcategory_ι _

/-- Restriction of colimit diagrams to their bases is a categorical fibration. -/
theorem categoricalFibrations_colimitDiagramRestriction [C.Quasicategory] :
    categoricalFibrations (colimitDiagramRestriction K C) := by
  let : (functorSimplicialSet K C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : Mono (simplicialJoinInl K (Δ[0] : SSet.{u})) := mono_inl K Δ[0]
  unfold colimitDiagramRestriction
  exact MorphismProperty.comp_mem _ _ _ categoricalFibrations_colimitDiagrams_ι
    (categoricalFibrations_of_quasicategoryIsofibrations
      (quasicategoryIsofibrations_pre_of_mono (simplicialJoinInl K (Δ[0] : SSet.{u})) C))

/-- **HTT §5.3.3, after Definition 5.3.3.1.** If every diagram of shape `K` in the
∞-category `C` has a colimit, then restriction from the full subcategory of `Fun(K▹, C)` on
the colimit diagrams to `Fun(K, C)` is a trivial Kan fibration. -/
theorem trivialKanFibrations_colimitDiagramRestriction [C.Quasicategory]
    (hcol : ∀ d : K ⟶ C, ∃ c : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c) :
    trivialKanFibrations (colimitDiagramRestriction K C) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨categoricalFibrations_colimitDiagramRestriction,
    LiteralColimitPreservingPresentability.categoricalEquivalences_colimitDiagramRestriction hcol⟩

/-- **HTT §5.3.3, after Definition 5.3.3.1.** For a κ-closed ∞-category `C` and a κ-small
simplicial set `K`, restriction from the colimit diagrams in `Fun(K▹, C)` to `Fun(K, C)` is a
trivial Kan fibration. -/
theorem IsKappaClosed.trivialKanFibrations_colimitDiagramRestriction {κ : Cardinal.{v}}
    (hC : IsKappaClosed C κ) (hK : HasCardinalLT K.N κ) :
    trivialKanFibrations (colimitDiagramRestriction K C) :=
  let := hC.quasicategory
  HigherToposTheory.trivialKanFibrations_colimitDiagramRestriction
    (hC.exists_colimitDiagram hK)

/-- A κ-closed ∞-category has a colimit functor for every κ-small shape: restriction of
colimit diagrams has a section. -/
theorem IsKappaClosed.exists_colimitDiagramSection {κ : Cardinal.{v}}
    (hC : IsKappaClosed C κ) (hK : HasCardinalLT K.N κ) :
    ∃ s : functorSimplicialSet K C ⟶ (colimitDiagrams K C : SSet.{u}),
      s ≫ colimitDiagramRestriction K C = 𝟙 _ :=
  exists_colimitDiagramSection_of_trivialKanFibrations
    (hC.trivialKanFibrations_colimitDiagramRestriction hK)

/-- **HTT §5.3.3, after Definition 5.3.3.1.** The section of the restriction of colimit
diagrams is unique up to a contractible ambiguity: the simplicial set of sections, the fiber
of `Fun(Fun(K, C), D) ⟶ Fun(Fun(K, C), Fun(K, C))` over the identity for `D` the colimit
diagrams, maps to the point by a trivial Kan fibration. -/
theorem trivialKanFibrations_colimitDiagramSections [C.Quasicategory]
    (hcol : ∀ d : K ⟶ C, ∃ c : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c) :
    trivialKanFibrations
      (pullback.snd ((ihom (functorSimplicialSet K C)).map (colimitDiagramRestriction K C))
        (functionSpaceDiagramPoint (𝟙 (functorSimplicialSet K C)))) := by
  have hr := trivialKanFibrations_colimitDiagramRestriction hcol
  apply trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr ⊢
  intro U V i hi
  let : Mono i := hi
  exact (Adjunction.hasLiftingProperty_iff (ihom.adjunction (functorSimplicialSet K C)) i
    (colimitDiagramRestriction K C)).1
    (hr ((tensorLeft (functorSimplicialSet K C)).map i)
      (inferInstance : Mono ((tensorLeft (functorSimplicialSet K C)).map i)))

/-- For a κ-closed ∞-category and a κ-small shape, the simplicial set of sections of the
restriction of colimit diagrams maps to the point by a trivial Kan fibration. -/
theorem IsKappaClosed.trivialKanFibrations_colimitDiagramSections {κ : Cardinal.{v}}
    (hC : IsKappaClosed C κ) (hK : HasCardinalLT K.N κ) :
    trivialKanFibrations
      (pullback.snd ((ihom (functorSimplicialSet K C)).map (colimitDiagramRestriction K C))
        (functionSpaceDiagramPoint (𝟙 (functorSimplicialSet K C)))) :=
  let := hC.quasicategory
  HigherToposTheory.trivialKanFibrations_colimitDiagramSections (hC.exists_colimitDiagram hK)

end HigherToposTheory
