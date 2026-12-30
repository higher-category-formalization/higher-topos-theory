module

public import HigherToposTheory.Chapter6.SpacesSliceChart
public import HigherToposTheory.Chapter6.SliceConnectivity
public import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
public import HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
public import HigherToposTheory.Chapter6.CechNerveZeroTruncation
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms
import all HigherToposTheory.Chapter5.Localizations
import all HigherToposTheory.Chapter6.SpacesSliceMappingModel
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter6.SpacesUniversalColimits
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter5.CartesianCorrespondenceRepresentability
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# Effective epimorphisms of spaces from final relative truncations (Hub #3459)

[HTT Corollary 6.5.1.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=679),
[HTT Proposition 6.2.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=592).

The `n = 0` part of HTT 6.5.1.14 in the ∞-category of spaces: a morphism
`f : X → Y` of `spaces` whose relative `k`-truncation (`k ≥ -1`) in `spaces_{/Y}` is final is an
effective epimorphism. The general input is a short argument with HTT 6.2.3.5
(`isFinal_iff_isEffectiveEpimorphism`): the final relative truncation `t` is `(-1)`-truncated and
final, and the localization unit `f → t` is surjective on morphisms into `(-1)`-truncated objects.
The spaces-specific inputs are:

- `spaces_hasZeroTruncationLimits` and `exists_cechNerveOf_spaces`: every morphism of spaces has a
  Čech nerve (limits of degreewise small shapes, HTT 4.2.4.8 for `spaces`).
- `spaces_hasUniversalColimitsOfShape_simplexOp`: geometric realizations are universal in spaces
  (HTT 6.1.3.14(1)).
- `spaces_exists_infinityColimit`: geometric realizations exist in spaces.

The remaining part of HTT 6.5.1.14 for `n ≥ 1` is the vanishing of the relative homotopy groups;
`isNConnective_spacesEdge_of_hasFinalRelativeTruncation` reduces the printed statement to
exactly that; `isNConnective_zero_spacesEdge_of_hasFinalRelativeTruncation` is the case `n = 0`.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.GroupoidResolution
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex

set_option backward.isDefEq.respectTransparency false in
/-- A localization morphism `e : a → b` relative to `P` lifts morphisms: every morphism from `a`
into an object of `P` factors through `b` up to homotopy, so in particular there is a morphism
from `b`. -/
theorem nonempty_edge_of_isLocalizationMorphism {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {a b : C _⦋0⦌} (e : Edge a b)
    (he : IsLocalizationMorphism P (SSet.yonedaEquiv.symm e.edge)) {z : C _⦋0⦌}
    (hz : P (SSet.HomotopyCategory.mk z)) (g : Edge a z) : Nonempty (Edge b z) := by
  obtain ⟨-, hiso⟩ := (isLocalizationMorphism_iff_isIso_precompose_edge P e).1 he
  have := hiso z hz
  obtain ⟨f, hx, hy, -⟩ := exists_homotopyEnrichmentEdge b z
    (homotopyEnrichmentEdge g ≫ inv (homotopyHomPrecompose (homotopyEnrichmentEdge e) (vtx C z)))
  subst hx hy
  exact ⟨edgeOfSimplicialMap f⟩

/-- **General step of HTT 6.5.1.14 (the effective epimorphism part).** In an ∞-category with
universal geometric realizations and Čech nerves, an edge `f` whose relative `k`-truncation
(`k ≥ -1`) in `C_{/Y}` is final is an effective epimorphism. -/
theorem isEffectiveEpimorphism_of_hasFinalRelativeTruncation {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {c d : C _⦋0⦌} {f : SSet.Edge c d}
    (_hW : ∃ W : AugmentedSimplicialObjectIn C, IsCechNerveOf W f) {k : ℤ} (hk : -1 ≤ k)
    (h : SpacesSliceMapping.HasFinalRelativeTruncation k f) : IsEffectiveEpimorphism f := by
  unfold SpacesSliceMapping.HasFinalRelativeTruncation at h
  obtain ⟨t, ht, unit, hloc⟩ := h
  have := quasicategory_simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)
  have hq : IsTruncatedObject (-1) t := ht.mono (by norm_num)
  refine (isFinal_iff_isEffectiveEpimorphism hU hColim hq ?_).1
    ((isTruncatedObject_neg_two_iff_isFinal t).1 ht)
  intro q' hq'
  constructor
  · rintro ⟨g⟩
    exact ⟨unit.comp g⟩
  · rintro ⟨g⟩
    exact nonempty_edge_of_isLocalizationMorphism _ unit hloc (hq'.mono hk) g

/-- Geometric realizations are universal in spaces (HTT 6.1.3.14(1) at the shape `Δ^op`). -/
theorem spaces_hasUniversalColimitsOfShape_simplexOp :
    HasUniversalColimitsOfShape (simplexCategoryNerve.{u + 1}).op spaces.{u} :=
  spaces_hasSmallUniversalColimits_original _

/-- Spaces admit colimits of every degreewise small simplicial diagram, as `∞`-colimits. -/
theorem spaces_exists_infinityColimit {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (d : K ⟶ spaces.{u}) : ∃ c, IsInfinityColimit d c := by
  obtain ⟨q, hq, hcol⟩ := exists_colimitDiagram_spaces d
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩, ?_⟩
  rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  exact hcol

/-- **HTT 6.5.1.14, effective epimorphism part, in spaces.** If the relative `k`-truncation
(`k ≥ -1`) of `spacesEdge f` in `spaces_{/Y}` is final, then `spacesEdge f` is an effective
epimorphism. -/
theorem isEffectiveEpimorphism_spacesEdge_of_hasFinalRelativeTruncation {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) {k : ℤ} (hk : -1 ≤ k)
    (h : SpacesSliceMapping.HasFinalRelativeTruncation k (spacesEdge f)) :
    IsEffectiveEpimorphism (spacesEdge f) :=
  isEffectiveEpimorphism_of_hasFinalRelativeTruncation spaces_hasUniversalColimitsOfShape_simplexOp
    spaces_exists_infinityColimit (exists_cechNerveOf_spaces _) hk h

/-- **HTT 6.5.1.14 in spaces, reduced to the homotopy groups.** If the relative `(n-1)`-truncation
of `spacesEdge f` in `spaces_{/Y}` is final, then `spacesEdge f` is `n`-connective as soon as its
homotopy groups below `n` (HTT 6.5.1.1, in `spaces_{/Y}`) vanish. -/
theorem isNConnective_spacesEdge_of_hasFinalRelativeTruncation {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) (n : ℕ)
    (h : SpacesSliceMapping.HasFinalRelativeTruncation ((n : ℤ) - 1) (spacesEdge f))
    (hπ : ∀ k : ℕ, k < n → HasTrivialHomotopyGroup (overcategoryVertex (spacesEdge f)) k) :
    IsNConnective (((n : WithTop ℕ) : WithBot (WithTop ℕ))) (spacesEdge f) :=
  ⟨isEffectiveEpimorphism_spacesEdge_of_hasFinalRelativeTruncation f (by omega) h,
    fun k hk ↦ hπ k (by exact_mod_cast hk)⟩

/-- **HTT Corollary 6.5.1.14 in spaces, `n = 0`.** A morphism of spaces whose relative
`(-1)`-truncation is final is `0`-connective. -/
theorem isNConnective_zero_spacesEdge_of_hasFinalRelativeTruncation {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y)
    (h : SpacesSliceMapping.HasFinalRelativeTruncation (((0 : ℕ) : ℤ) - 1) (spacesEdge f)) :
    IsNConnective ((((0 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))) (spacesEdge f) :=
  isNConnective_spacesEdge_of_hasFinalRelativeTruncation f 0 h (fun k hk ↦ absurd hk (by omega))

end

end HigherToposTheory
