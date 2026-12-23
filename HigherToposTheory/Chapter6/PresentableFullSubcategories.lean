module

public import HigherToposTheory.Chapter5.KappaFilteredColimitObjects
public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.SlicePresentability

import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.LocallySmallQuasicategories
import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.SliceTopoi
import all HigherToposTheory.Chapter5.AdjointCompactObjects
import all HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import all HigherToposTheory.Chapter5.KappaFilteredColimitObjects
import all HigherToposTheory.Chapter6.SlicePresentability

/-!
# Presentable full subcategories

Here `κ`-accessible and presentable are the notions `IsKappaAccessibleQuasicategory` and
`IsPresentableQuasicategory`: accessibility is generation by a small full subcategory of
`κ`-compact objects under `κ`-filtered colimits, together with local smallness ([HTT Proposition
5.4.2.2 (3)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=441)).

* `isPresentableQuasicategory_fullSubcategory_of_isStableUnderSmallColimits`: let `X` be locally
  small with small colimits, and let `P` be a class of objects which is stable under small
  colimits. If the objects of `P` are the `κ`-filtered colimits of a small family of objects of `P`
  which are `κ`-compact in `X`, then the full subcategory on `P` is presentable.
* `IsQuasicategoryLeftAdjoint.isKappaAccessibleQuasicategory`: an accessible localization of a
  `κ`-accessible ∞-category with small colimits is `κ`-accessible, if the localization functor is
  `κ`-continuous.
* `IsInfinityTopos.isPresentableQuasicategory`: an ∞-topos is presentable.

The proofs use that a fully faithful functor which preserves `κ`-filtered colimits reflects
`κ`-compact objects (`IsKappaCompactObject.of_isFullyFaithful`), and that a small set of objects of
a locally small ∞-category is the set of values of a fully faithful functor from a small ∞-category
(`IsLocallySmallQuasicategory.exists_isFullyFaithful_essentialImageProperty`).
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Compactness and local smallness along fully faithful functors -/

/-- A fully faithful functor which preserves small `κ`-filtered colimits reflects `κ`-compact
objects. -/
theorem IsKappaCompactObject.of_isFullyFaithful {C D : SSet.{v}} {F : C ⟶ D} {κ : Cardinal.{w}}
    (hF : SimplicialMap.IsFullyFaithful F) (hκ : IsSmallKappaContinuous.{v, w, u} F κ) {x : C _⦋0⦌}
    (hx : IsKappaCompactObject.{v, w, u} κ (F.app (op ⦋0⦌) x)) :
    IsKappaCompactObject.{v, w, u} κ x := by
  have := hκ.domain.quasicategory
  have := hκ.codomain
  refine ⟨hκ.domain, fun {K} _ hK c hc ↦ (compactTestCone_iff_geometric x c).2 ?_⟩
  refine (LeftFibrationCovariantZigzag.geometric_restriction_iff
    (pointSliceRestriction_zigzag x c F rfl fun y ↦ ?_) (simplicialRightConeDiagram.app K)).2
    ((compactTestCone_iff_geometric _ _).1 (hx.2 hK _ (hκ.preserves_colimit hK c hc)))
  rw [← leftMappingSpacePostcomp_eq_leftMappingSpaceMap]
  exact (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp
    F).1 hF x (SSet.yonedaEquiv (y ≫ c))

/-- An ∞-category with a fully faithful functor to a locally small ∞-category is locally small. -/
theorem IsLocallySmallQuasicategory.of_isFullyFaithful {C D : SSet.{v}} [C.Quasicategory]
    [D.Quasicategory] {F : C ⟶ D} (hF : SimplicialMap.IsFullyFaithful F)
    (hD : IsLocallySmallQuasicategory.{u, v} D) : IsLocallySmallQuasicategory.{u, v} C := by
  intro x y
  have := rightMappingSpace_kanComplex x y
  have := rightMappingSpace_kanComplex (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)
  obtain ⟨r, h₁, h₂⟩ :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap F).1 hF x y
  exact isEssentiallySmallSpace_of_homotopyInverse r ⟨rightMappingSpaceMap F x y, h₂, h₁⟩
    (hD _ _)

/-- In a locally small ∞-category `X`, every small set of objects is up to equivalence the set of
values of a fully faithful functor `g : B ⟶ X` from a small ∞-category. -/
theorem IsLocallySmallQuasicategory.exists_isFullyFaithful_essentialImageProperty {X : SSet.{v}}
    [X.Quasicategory] (hX : IsLocallySmallQuasicategory.{u, v} X) (S : Set (X _⦋0⦌))
    [hS : Small.{u} S] :
    ∃ (B : SSet.{v}) (_ : B.Quasicategory) (_ : FunctorToTypes.Small.{u} B) (g : B ⟶ X),
      SimplicialMap.IsFullyFaithful g ∧ ∀ x : X _⦋0⦌,
        essentialImageProperty g (HomotopyCategory.mk x) ↔
          ∃ s ∈ S, Nonempty (HomotopyCategory.mk s ≅ HomotopyCategory.mk x) := by
  let P : ObjectProperty X.HomotopyCategory := fun x ↦ HomotopyCategory.objEquiv x ∈ S
  obtain ⟨B, hBs, hB, e, he⟩ :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall X).1 hX S hS
  have : (fullSubcategory X P : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  open LeanFormalizations.Quasicategories in
  have hesq := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
    e).1 he).1
  refine ⟨B, hB, hBs, e ≫ (fullSubcategory X P).ι,
    SimplicialMap.IsFullyFaithful.comp ((SimplicialMap.isGeometricEquivalence_iff e).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e he)).1
      (isFullyFaithful_fullSubcategory_ι P), fun x ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨b, i⟩
    let b₀ : B _⦋0⦌ := HomotopyCategory.objEquiv b
    exact ⟨(e.app (op ⦋0⦌) b₀).val, (mem_fullSubcategory_obj_zero P _).1
      (e.app (op ⦋0⦌) b₀).property, i⟩
  · rintro ⟨s, hs, ⟨i⟩⟩
    let s' : (fullSubcategory X P : SSet.{v}) _⦋0⦌ := ⟨s, (mem_fullSubcategory_obj_zero P s).2 hs⟩
    obtain ⟨b, ⟨j⟩⟩ := hesq.mem_essImage (HomotopyCategory.mk s')
    exact ⟨b, ⟨(mapHomotopyCategory (fullSubcategory X P).ι).mapIso j ≪≫ i⟩⟩

/-! ### A criterion for presentability -/

/-- Let `X` be a locally small ∞-category with small colimits, and let `P` be a class of objects
which is stable under small colimits. Suppose that there is a fully faithful functor `g : B ⟶ X`
from a small ∞-category with values in the `κ`-compact objects of `X` which belong to `P`, and
that every object of `P` is a `κ`-filtered colimit of values of `g`. Then the full subcategory on
`P` is `κ`-accessible. -/
theorem isKappaAccessibleQuasicategory_fullSubcategory_of_isStableUnderSmallColimits
    {X B : SSet.{v}} [X.Quasicategory] [B.Quasicategory] [hB : FunctorToTypes.Small.{u} B]
    {κ : Cardinal.{w}} (hκ : κ.IsRegular) (hC : AdmitsSmallColimits.{u} X)
    {P : ObjectProperty X.HomotopyCategory} (hP : IsStableUnderSmallColimits.{u} P) {g : B ⟶ X}
    (hg : SimplicialMap.IsFullyFaithful g)
    (hcompact : ∀ b : B _⦋0⦌, IsKappaCompactObject.{v, w, u} κ (g.app (op ⦋0⦌) b))
    (hgP : ∀ b : B _⦋0⦌, P (HomotopyCategory.mk (g.app (op ⦋0⦌) b)))
    (hPg : P ≤ kappaFilteredColimitObjects.{u} g κ) :
    IsKappaAccessibleQuasicategory.{v, w, u} (fullSubcategory X P : SSet.{v}) κ := by
  have : (fullSubcategory X P : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  have hι := isFullyFaithful_fullSubcategory_ι P
  have hcol : HasSmallKappaFilteredColimits.{v, w, u} (fullSubcategory X P : SSet.{v}) κ :=
    ⟨inferInstance, hκ, fun {_} _ _ d ↦
      IsStableUnderSmallColimits.admitsSmallColimits hP hC d⟩
  have hcont : IsSmallKappaContinuous.{v, w, u} (fullSubcategory X P).ι κ :=
    ⟨hcol, inferInstance, fun {_} _ _ c hc ↦
      (IsStableUnderSmallColimits.isColimitDiagram_comp_ι_iff hP hC c).2 hc⟩
  let g' : B ⟶ (fullSubcategory X P : SSet.{v}) :=
    Subcomplex.lift g (range_le_fullSubcategory_of_vertices _ _ hgP)
  have hg' : g' ≫ (fullSubcategory X P).ι = g := Subcomplex.lift_ι _ _
  refine ⟨hcol, B, inferInstance, hB, g',
    isFullyFaithful_of_comp_isFullyFaithful hι (hg'.symm ▸ hg), fun b ↦
      IsKappaCompactObject.of_isFullyFaithful hι hcont (hcompact b), fun x ↦ ?_⟩
  obtain ⟨K, hK, hKκ, d, c, hd, hc, ⟨i⟩⟩ := hPg _ ((mem_fullSubcategory_obj_zero P x.val).1 x.2)
  obtain ⟨c', hd', hc'⟩ := hP (d ≫ g') c
    (hd.trans ((congrArg (d ≫ ·) hg').symm.trans (Category.assoc _ _ _).symm)) hc
  obtain ⟨ff⟩ := hι.ordinary
  subst hc'
  exact ⟨K, hK, hKκ, d, c', hd', isColimitDiagram_of_fullSubcategory P c' hc,
    ⟨ff.preimageIso i⟩⟩

/-- Let `X` be a locally small ∞-category with small colimits, and let `P` be a class of objects
which is stable under small colimits. Suppose that there is a fully faithful functor `g : B ⟶ X`
from a small ∞-category with values in the `κ`-compact objects of `X` which belong to `P`, and
that every object of `P` is a `κ`-filtered colimit of values of `g`. Then the full subcategory on
`P` is presentable. -/
theorem isPresentableQuasicategory_fullSubcategory_of_isStableUnderSmallColimits
    {X B : SSet.{v}} [X.Quasicategory] [B.Quasicategory] [FunctorToTypes.Small.{u} B]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hX : IsLocallySmallQuasicategory.{u, v} X)
    (hC : AdmitsSmallColimits.{u} X)
    {P : ObjectProperty X.HomotopyCategory} (hP : IsStableUnderSmallColimits.{u} P) {g : B ⟶ X}
    (hg : SimplicialMap.IsFullyFaithful g)
    (hcompact : ∀ b : B _⦋0⦌, IsKappaCompactObject.{v, u, u} κ (g.app (op ⦋0⦌) b))
    (hgP : ∀ b : B _⦋0⦌, P (HomotopyCategory.mk (g.app (op ⦋0⦌) b)))
    (hPg : P ≤ kappaFilteredColimitObjects.{u} g κ) :
    IsPresentableQuasicategory.{u, v} (fullSubcategory X P : SSet.{v}) := by
  have : (fullSubcategory X P : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  exact ⟨⟨hX.of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι P), κ,
    isKappaAccessibleQuasicategory_fullSubcategory_of_isStableUnderSmallColimits hκ hC hP hg
      hcompact hgP hPg⟩, IsStableUnderSmallColimits.admitsSmallColimits hP hC⟩

/-! ### Accessible localizations -/

/-- Let `L : C ⟶ X` be left adjoint to a fully faithful functor `R`, where `C` is locally small,
has small colimits and is `κ`-accessible. If `L ≫ R` preserves small `κ`-filtered colimits, then
`X` is `κ`-accessible. -/
theorem IsQuasicategoryLeftAdjoint.isKappaAccessibleQuasicategory {C X : SSet.{v}} {L : C ⟶ X}
    {R : X ⟶ C} (adj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hloc : IsLocallySmallQuasicategory.{u, v} C) (hC : AdmitsSmallColimits.{u} C)
    {κ : Cardinal.{u}} (hacc : IsKappaAccessibleQuasicategory.{v, u, u} C κ)
    (hκ : IsKappaContinuousOfSize (L ≫ R) κ) :
    IsKappaAccessibleQuasicategory.{v, u, u} X κ := by
  obtain ⟨M, -, -⟩ := id adj
  have : C.Quasicategory := M.sourceQuasicategory
  have : X.Quasicategory := M.targetQuasicategory
  have hX : AdmitsSmallColimits.{u} X := adj.admitsSmallColimits hR hC
  have hcol : HasSmallKappaFilteredColimits.{v, u, u} X κ :=
    ⟨inferInstance, hκ.isRegular, fun {_} _ _ d ↦ hX d⟩
  have hcont : IsSmallKappaContinuous.{v, u, u} R κ := ⟨hcol, inferInstance, fun {K} _ hK c hc ↦
    adj.isColimitDiagram_comp_right hR (fun d ↦ hC d)
      (fun c hc ↦ hκ.preserves_colimit hK c hc) c hc⟩
  obtain ⟨-, B, _, hBs, g, hg, hgc, hgen⟩ := hacc
  have : Small.{u} (B _⦋0⦌) := hBs (Opposite.op ⦋0⦌)
  obtain ⟨A, _, hA, i, hi, hiS⟩ := (hloc.of_isFullyFaithful
    hR).exists_isFullyFaithful_essentialImageProperty (Set.range ((g ≫ L).app (Opposite.op ⦋0⦌)))
  refine ⟨hcol, A, inferInstance, hA, i, hi, fun a ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨_, ⟨b, rfl⟩, ⟨j⟩⟩ := (hiS _).1 ⟨HomotopyCategory.mk a, ⟨Iso.refl _⟩⟩
    exact (adj.isKappaCompactObject_image hcont (hgc b)).of_iso j
  · obtain ⟨K, hK, hKκ, d, c, hd, hc, ⟨e⟩⟩ := hgen (R.app (Opposite.op ⦋0⦌) x)
    have hc' := adj.isColimitDiagram_comp c hc
    obtain ⟨K', hK', hKκ', d', c', hd', hcc', ⟨e'⟩⟩ :=
      kappaFilteredColimitObjects_colimitConeApex_of_essentialImage hX hi hKκ (c ≫ L) hc'
        fun k ↦ (hiS _).2 ⟨_, ⟨d.app (Opposite.op ⦋0⦌) k, rfl⟩,
          ⟨eqToIso (congrArg HomotopyCategory.mk
          (congrArg (fun q : K ⟶ X ↦ q.app (Opposite.op ⦋0⦌) k)
            ((congrArg (· ≫ L) hd).symm.trans (Category.assoc _ _ _))))⟩⟩
    refine ⟨K', hK', hKκ', d', c', hd', hcc', ⟨e' ≪≫ (mapHomotopyCategory L).mapIso e ≪≫ ?_⟩⟩
    exact ((adj.areHomotopic_counit hR).nonempty_iso_app x).some

/-- **An ∞-topos is presentable.** This is the comparison of [HTT Definition
6.1.0.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=547) with the presentable ∞-categories
of [HTT Definition 5.5.0.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=474). -/
theorem IsInfinityTopos.isPresentableQuasicategory {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) : IsPresentableQuasicategory.{u, u + 1} X := by
  have hXC : AdmitsSmallColimits.{u} X := hX.admitsSmallColimits
  obtain ⟨C, _, L, R, adj, hR, -, κ, hκ⟩ := hX
  obtain ⟨M, -, -⟩ := id adj
  have : X.Quasicategory := M.targetQuasicategory
  let e : printedPresheaves C ≅ PresheafAmbient.presheaves.{u, u + 1} C :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.symm.toIso) (fun _ ↦ rfl)
  have he := categoricalEquivalences.of_isIso e.hom
  have hloc : IsLocallySmallQuasicategory.{u, u + 1} (PresheafAmbient.presheaves.{u, u + 1} C) :=
    (isLocallySmallQuasicategory_printedPresheaves C).of_categoricalEquivalences he
  exact ⟨⟨hloc.of_isFullyFaithful hR, κ, adj.isKappaAccessibleQuasicategory hR hloc
    (admitsSmallColimits_presheaves C)
    (isKappaAccessibleQuasicategory_of_categoricalEquivalences he
      (isKappaAccessibleQuasicategory_printedPresheaves C hκ.isRegular)) hκ⟩, hXC⟩

end

end HigherToposTheory
