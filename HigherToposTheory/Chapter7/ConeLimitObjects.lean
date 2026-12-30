module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter7.FunctorFilteredColimits

import HigherToposTheory.Chapter3.CovariantMappingSimplexApproximation
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter5.FilteredColimitLimitDiagrams
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.UniversalColimits

/-!
# Functors which send given cones to limit cones

For a family `c` of cones in `A` we study the full subcategory of `Fun(A, C)` of all functors which
send the cones of the family to limit cones.

* `coneLimitObjects_of_iso`: the condition is invariant under equivalence.
* `coneLimitObjects_colimitConeApex`: for diagrams of spaces and `κ`-small cones the subcategory is
  closed under `κ`-filtered colimits, since these commute with `κ`-small limits.

We also collect consequences of a trivial Kan fibration from a full subcategory `W` of `E` to `A`
for its sections `A ⟶ W ⟶ E`: they are fully faithful with essential image `W`, and preserve all
colimits which `W` inherits from `E`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u w

namespace HigherToposTheory

noncomputable section

variable {A C : SSet.{u}} {ι : Type w} {K : ι → SSet.{u}} (c : ∀ i, simplicialLeftCone (K i) ⟶ A)

/-- For a family `c` of cones in `A`: the functors from `A` to `C` which send every cone in the
family to a limit cone. -/
@[expose] def coneLimitObjects (C : SSet.{u}) : ObjectProperty ((ihom A).obj C).HomotopyCategory :=
  fun x ↦ ∀ i, IsLimitDiagram (c i ≫ (functionSpaceVertexEquiv A C).symm
    (HomotopyCategory.objEquiv x))

theorem coneLimitObjects_mk (F : A ⟶ C) :
    coneLimitObjects c C (HomotopyCategory.mk (functionSpaceVertexEquiv A C F)) ↔
      ∀ i, IsLimitDiagram (c i ≫ F) := by
  refine forall_congr' fun i ↦ ?_
  change IsLimitDiagram (c i ≫ (functionSpaceVertexEquiv A C).symm
    (functionSpaceVertexEquiv A C F)) ↔ _
  rw [Equiv.symm_apply_apply]

/-- A functor equivalent to one which sends the cones to limit cones does so as well. -/
theorem coneLimitObjects_of_iso [C.Quasicategory] {x y : ((ihom A).obj C).HomotopyCategory}
    (e : x ≅ y) (h : coneLimitObjects c C x) : coneLimitObjects c C y := by
  obtain ⟨F, rfl⟩ := (HomotopyCategory.objEquiv.trans
    (functionSpaceVertexEquiv A C).symm).symm.surjective x
  obtain ⟨G, rfl⟩ := (HomotopyCategory.objEquiv.trans
    (functionSpaceVertexEquiv A C).symm).symm.surjective y
  have hFG : AreHomotopic F G := (areHomotopic_iff_nonempty_iso F G).2 ⟨e⟩
  refine (coneLimitObjects_mk c G).2 fun i ↦ ?_
  exact (isLimitDiagram_iff_of_areHomotopic (hFG.comp_left (c i))).1
    ((coneLimitObjects_mk c F).1 h i)

end

noncomputable section

variable {A : SSet.{u + 1}} {ι : Type w} {K : ι → SSet.{u + 1}}
  (c : ∀ i, simplicialLeftCone (K i) ⟶ A)

/-- The presheaves of spaces which send given `κ`-small cones to limit cones are closed under
`κ`-filtered colimits. -/
theorem coneLimitObjects_colimitConeApex {κ : Cardinal.{u}} (hκ : ∀ i, HasCardinalLT (K i).N κ)
    {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I] (hI : IsKappaFiltered I κ)
    (q : simplicialRightCone I ⟶ (ihom A).obj spaces.{u}) (hq : IsColimitDiagram q)
    (h : ∀ k : I _⦋0⦌, coneLimitObjects c spaces.{u}
      (HomotopyCategory.mk ((simplicialRightConeDiagram.app I ≫ q).app (op ⦋0⦌) k))) :
    coneLimitObjects c spaces.{u} (HomotopyCategory.mk (colimitConeApex q)) := fun i ↦
  hI.isLimitDiagram_comp_of_pointwise_colimitDiagram (hκ i) (c i) q
    (fun _ ↦ (isColimitDiagram_functorSpaces_iff q).1 hq _) fun k ↦ h k i

end

noncomputable section

variable {A E : SSet.{u}} [A.Quasicategory] [E.Quasicategory]
  {W : ObjectProperty E.HomotopyCategory}

omit [A.Quasicategory] in
/-- Let `W` be a property of the objects of `E` which is invariant under equivalence, and let
`s : W ⟶ A` be a trivial Kan fibration. If a functor `R : A ⟶ E` takes values in `W` and is a
section of `s`, then `R` is fully faithful and its essential image is `W`. -/
theorem isFullyFaithful_and_essentialImageProperty_of_section
    (hW : ∀ {x y : E.HomotopyCategory}, (x ≅ y) → W x → W y)
    {s : (fullSubcategory E W : SSet.{u}) ⟶ A} (hs : trivialKanFibrations s)
    {R' : A ⟶ (fullSubcategory E W : SSet.{u})} (hR : R' ≫ s = 𝟙 A) :
    SimplicialMap.IsFullyFaithful (R' ≫ (fullSubcategory E W).ι) ∧
      essentialImageProperty (R' ≫ (fullSubcategory E W).ι) = W := by
  let : (fullSubcategory E W : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hs' : SimplicialMap.IsCategoricalEquivalence s :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences s).2
      (categoricalEquivalence_of_rlp_monomorphisms (by rwa [SSet.rlp_monomorphisms]))
  have hR' : SimplicialMap.IsCategoricalEquivalence R' :=
    SimplicialMap.IsCategoricalEquivalence.of_postcomp hs'
      (hR ▸ SimplicialMap.IsCategoricalEquivalence.id A)
  refine ⟨((SimplicialMap.isGeometricEquivalence_iff R').1 hR').1.comp
    (isFullyFaithful_fullSubcategory_ι _), ?_⟩
  ext x
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  constructor
  · rintro ⟨y, ⟨e⟩⟩
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    exact hW e ((mem_fullSubcategory_obj_zero W _).1 (R'.app (op ⦋0⦌) y).2)
  · intro hx
    let x' : (fullSubcategory E W : SSet.{u}) _⦋0⦌ := ⟨x, (mem_fullSubcategory_obj_zero W x).2 hx⟩
    have := hR'.isEquivalence_mapHomotopyCategory
    let y := (SSet.mapHomotopyCategory R').objPreimage (HomotopyCategory.mk x')
    let e := (SSet.mapHomotopyCategory R').objObjPreimageIso (HomotopyCategory.mk x')
    exact ⟨y, ⟨(SSet.mapHomotopyCategory (fullSubcategory E W).ι).mapIso e⟩⟩

/-- In the situation of `isFullyFaithful_and_essentialImageProperty_of_section`, suppose that every
diagram in `W` of shape `I` has a colimit in `E`, and that this colimit belongs to `W`. Then `R`
preserves colimits of shape `I`. -/
theorem isColimitDiagram_comp_section {I : SSet.{u}}
    {s : (fullSubcategory E W : SSet.{u}) ⟶ A} (hs : trivialKanFibrations s)
    {R' : A ⟶ (fullSubcategory E W : SSet.{u})} (hR : R' ≫ s = 𝟙 A)
    (hcol : ∀ d : I ⟶ (fullSubcategory E W : SSet.{u}), ∃ q : simplicialRightCone I ⟶ E,
      simplicialRightConeDiagram.app I ≫ q = d ≫ (fullSubcategory E W).ι ∧ IsColimitDiagram q ∧
        W (HomotopyCategory.mk (colimitConeApex q)))
    (r : simplicialRightCone I ⟶ A) (hr : IsColimitDiagram r) :
    IsColimitDiagram (r ≫ R' ≫ (fullSubcategory E W).ι) := by
  let : (fullSubcategory E W : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hs' : SimplicialMap.IsCategoricalEquivalence s :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences s).2
      (categoricalEquivalence_of_rlp_monomorphisms (by rwa [SSet.rlp_monomorphisms]))
  have hR' : SimplicialMap.IsCategoricalEquivalence R' :=
    SimplicialMap.IsCategoricalEquivalence.of_postcomp hs'
      (hR ▸ SimplicialMap.IsCategoricalEquivalence.id A)
  obtain ⟨q, hq, hcolim, hW⟩ := hcol (simplicialRightConeDiagram.app I ≫ r ≫ R')
  let q' : simplicialRightCone I ⟶ (fullSubcategory E W : SSet.{u}) :=
    Subcomplex.lift q (range_le_fullSubcategory_of_vertices _ _ fun v ↦ by
      obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := simplicialJoin_vertex_mem_range I Δ[0] v
      · have h := ConcreteCategory.congr_hom (congr_app hq (op ⦋0⦌)) k
        exact (congrArg (fun z ↦ W (HomotopyCategory.mk z)) h).mpr
          ((mem_fullSubcategory_obj_zero W _).1
            ((simplicialRightConeDiagram.app I ≫ r ≫ R').app (op ⦋0⦌) k).2)
      · obtain rfl : k = SSet.yonedaEquiv (𝟙 Δ[0]) := SSet.yonedaEquiv.symm.injective
          (stdSimplex.isTerminalObj₀.hom_ext _ _)
        exact hW)
  have hq' : q' ≫ (fullSubcategory E W).ι = q := Subcomplex.lift_ι _ _
  refine Eq.mp (congrArg IsColimitDiagram (Category.assoc r R' _)) ?_
  refine isColimitDiagram_comp_of_base_eq (fullSubcategory E W).ι (r := q') ?_
    ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence hR' r).2 hr)
    (isColimitDiagram_of_fullSubcategory W q' (Eq.mpr (congrArg IsColimitDiagram hq') hcolim))
    (Eq.mpr (congrArg IsColimitDiagram hq') hcolim)
  rw [← cancel_mono (fullSubcategory E W).ι]
  exact hq.symm.trans ((congrArg (simplicialRightConeDiagram.app I ≫ ·) hq'.symm).trans
    (Category.assoc _ _ _).symm)

end

end HigherToposTheory
