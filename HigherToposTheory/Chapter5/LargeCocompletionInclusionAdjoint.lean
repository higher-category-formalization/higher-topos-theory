module

public import HigherToposTheory.Chapter5.CocompletionInclusionAdjoint
public import HigherToposTheory.Chapter5.FiniteCoproductCocompletion
public import HigherToposTheory.Chapter5.FreeCocompletionExistence
public import HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter5.FreeCocompletionExistence
import all HigherToposTheory.Chapter5.FreeCocompletionProperty
import all HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import all HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.CartesianClassifierUniqueness
import HigherToposTheory.Chapter6.PresentableFullSubcategories

/-!
# Free cocompletions of large ∞-categories and HTT Corollary 5.3.6.10

[HTT Corollary 5.3.6.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=434) (April 9, 2017,
printed p. 416): for classes `𝒦 ⊆ 𝒦'` of simplicial sets, the inclusion
`Ĉat_∞^{𝒦'} ⊆ Ĉat_∞^{𝒦}` of not necessarily small ∞-categories admits a left adjoint
`C ↦ P_𝒦^{𝒦'}(C)`.

`HigherToposTheory.CocompletionInclusionAdjoint.exists_leftAdjoint_catInfinityColimitInclusion`
proves this for `Cat_∞^{𝒦}` in any universe, given a free cocompletion `P_𝒦^{𝒦'}(C)` in the
universe of `C` for every `C`. This file constructs these free cocompletions.

## Universes and scope

Following [HTT §1.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=69), "small" means
`u`-small and a not necessarily small ∞-category is a quasicategory `C : SSet.{u + 1}`. The
∞-category `Ĉat_∞^{𝒦}` is `catInfinityColimit 𝒦` for a class `𝒦 : ObjectProperty SSet.{u + 1}`.
This file proves the corollary for every class `𝒦'` whose members have fewer than `κ` simplices in
each degree, for some cardinal `κ : Cardinal.{u + 1}`; the bound passes to `𝒦` through `𝒦 ≤ 𝒦'`.
Every set-sized class of shapes in `SSet.{u + 1}` is bounded in this sense, and so is the class of
all degreewise `u`-small simplicial sets (with `κ = univ.{u, u + 1}`). The bound is used to find a
`(u + 1)`-small set of representative relations and to bound the length of a transfinite
construction. Classes `𝒦'` with no such bound, for example the class of all of `SSet.{u + 1}`, are
not treated here.

## The construction

Let `C : SSet.{u + 1}` and let `R` be the `𝒦`-indexed colimit diagrams in `C`.

1. A `(u + 1)`-small subcollection `R₀ ⊆ R` (one shape in each isomorphism class, realized with
   simplices in a fixed type of cardinality `κ`) imposes the same relations.
2. HTT Proposition 5.3.6.2 (`PresentsRelations.isFreeCocompletion`) gives a free cocompletion `P`
   of the lift of `C` to `SSet.{u + 2}`, as a full subcategory of presheaves on `C`. Hence `P` is
   locally `(u + 1)`-small.
3. `P` is generated under colimits of shapes in `𝒦'` by the `(u + 1)`-small set of objects coming
   from `C`. A transfinite induction of length `succ (max κ ℵ₀)` (a regular cardinal) shows that
   `P` has a `(u + 1)`-small set of equivalence classes of objects
   (`IsColimitGenerated.isEssentiallySmallQuasicategory`). So `P` is essentially `(u + 1)`-small
   (HTT Proposition 5.4.1.7) and equivalent to the lift of a quasicategory `P₀ : SSet.{u + 1}`.
4. The universal property descends from the lifted universe to `SSet.{u + 1}`
   (`IsFreeCocompletion.of_universeLift`), because universe lift preserves and reflects colimit
   diagrams, internal homs and categorical equivalences.

## Main results

* `IsFreeCocompletion.of_universeLift`: descent of the universal property along universe lift.
* `IsColimitGenerated.isEssentiallySmallQuasicategory`: an ∞-category generated under colimits of
  boundedly small shapes by a small set of objects, with small mapping spaces, is essentially
  small.
* `exists_isFreeCocompletion_colimitDiagramsIndexedBy`: `P_𝒦^{𝒦'}(C)` exists in the universe of
  the large ∞-category `C` when the shapes in `𝒦'` are bounded by a cardinal.
* `CocompletionInclusionAdjoint.exists_leftAdjoint_catInfinityColimitInclusion_of_bounded`:
  **HTT Corollary 5.3.6.10** for classes of shapes bounded by a cardinal, without the family of
  free cocompletions as a hypothesis.
* `CocompletionInclusionAdjoint.exists_leftAdjoint_catInfinityColimitInclusion_of_small`: the
  special case of degreewise `u`-small shapes.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff fullyFaithfulSSetULift)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

open IndAmbient (lift liftCone descendCone liftCone_descendCone liftCone_diagram
  isColimitDiagram_liftCone_iff)

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Universe lift of colimits and of the universal property -/

private theorem liftCone_comp_map {K X Y : SSet.{v}} (q : simplicialRightCone K ⟶ X) (f : X ⟶ Y) :
    liftCone.{v, w} (q ≫ f) = liftCone.{v, w} q ≫ lift.{v, w}.map f := by
  simp only [liftCone, Functor.map_comp, Category.assoc]

private theorem colimitConeApex_rightConeMap {L M X : SSet.{v}} (i : L ⟶ M)
    (e : simplicialRightCone M ⟶ X) :
    colimitConeApex (simplicialRightConeFunctor.map i ≫ e) = colimitConeApex e :=
  congrArg (e.app (op ⦋0⦌)) (simplicialRightConeVertex_map i)

/-- A functor preserves the colimits indexed by `𝒦` if and only if its lift to a larger universe
preserves the colimits indexed by the lifted shapes. -/
theorem preservesColimitsIndexedBy_universeLift_iff {𝒦 : ObjectProperty SSet.{v}} {X Y : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y) :
    PreservesColimitsIndexedBy (universeLiftShapes.{v, w} 𝒦) (lift.{v, w}.map f) ↔
      PreservesColimitsIndexedBy 𝒦 f := by
  let : (lift.{v, w}.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  let : (lift.{v, w}.obj Y).Quasicategory := (quasicategory_ulift_iff Y).2 inferInstance
  constructor
  · intro h K hK q hq
    have h' := h (show universeLiftShapes.{v, w} 𝒦 (lift.{v, w}.obj K) from ⟨K, hK, ⟨Iso.refl _⟩⟩)
      (liftCone.{v, w} q)
      ((isColimitDiagram_liftCone_iff q).2 hq)
    rw [← liftCone_comp_map] at h'
    exact (isColimitDiagram_liftCone_iff _).1 h'
  · rintro h K' ⟨K, hK, ⟨e⟩⟩ q' hq'
    have hc := (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) q').1 hq'
    have hd : IsColimitDiagram
        (descendCone.{v, w} (simplicialRightConeFunctor.map e.inv ≫ q')) :=
      (isColimitDiagram_liftCone_iff _).1 (by rw [liftCone_descendCone]; exact hc)
    have h' := (isColimitDiagram_liftCone_iff.{v, w} _).2 (h hK _ hd)
    rw [liftCone_comp_map, liftCone_descendCone, Category.assoc] at h'
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) (q' ≫ lift.{v, w}.map f)).2 h'

/-- A functor carries `R` to colimit diagrams if and only if its lift to a larger universe carries
the lifted diagrams to colimit diagrams. -/
theorem carriesToColimits_universeLift_iff {X Y : SSet.{v}} {R : DiagramCollection X}
    (f : X ⟶ Y) :
    CarriesToColimits (universeLiftDiagrams.{v, w} R) (lift.{v, w}.map f) ↔
      CarriesToColimits R f := by
  constructor
  · intro h K p hp
    have h' := h (liftCone.{v, w} p) ⟨⟨K, p⟩, hp, rfl⟩
    rw [← liftCone_comp_map] at h'
    exact (isColimitDiagram_liftCone_iff _).1 h'
  · rintro h K' p' ⟨⟨K, p⟩, hp, he⟩
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj he
    subst h₁
    obtain rfl := eq_of_heq h₂
    rw [← liftCone_comp_map]
    exact (isColimitDiagram_liftCone_iff _).2 (h p hp)

/-- The lift of a full subcategory, compared with a full subcategory of a lifted simplicial set. -/
private def liftFullSubcategoryHom {X : SSet.{v}} {Y : SSet.{max v w}} (E : lift.{v, w}.obj X ⟶ Y)
    (Φ : ObjectProperty X.HomotopyCategory) (Ψ : ObjectProperty Y.HomotopyCategory)
    (h : ∀ x : X _⦋0⦌, Φ (HomotopyCategory.mk x) →
      Ψ (HomotopyCategory.mk (E.app (op ⦋0⦌) (ULift.up x)))) :
    lift.{v, w}.obj (fullSubcategory X Φ : SSet.{v}) ⟶ (fullSubcategory Y Ψ : SSet.{max v w}) :=
  Subcomplex.lift (lift.{v, w}.map (fullSubcategory X Φ).ι ≫ E)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦
      h x.down.1 ((mem_fullSubcategory_obj_zero Φ _).1 x.down.2))

private theorem liftFullSubcategoryHom_ι {X : SSet.{v}} {Y : SSet.{max v w}}
    (E : lift.{v, w}.obj X ⟶ Y)
    (Φ : ObjectProperty X.HomotopyCategory) (Ψ : ObjectProperty Y.HomotopyCategory)
    (h : ∀ x : X _⦋0⦌, Φ (HomotopyCategory.mk x) →
      Ψ (HomotopyCategory.mk (E.app (op ⦋0⦌) (ULift.up x)))) :
    liftFullSubcategoryHom E Φ Ψ h ≫ (fullSubcategory Y Ψ).ι =
      lift.{v, w}.map (fullSubcategory X Φ).ι ≫ E :=
  Subcomplex.lift_ι _ _

private theorem isIso_liftFullSubcategoryHom {X : SSet.{v}} {Y : SSet.{max v w}}
    (E : lift.{v, w}.obj X ⟶ Y)
    [IsIso E] (Φ : ObjectProperty X.HomotopyCategory) (Ψ : ObjectProperty Y.HomotopyCategory)
    (h : ∀ x : X _⦋0⦌, Φ (HomotopyCategory.mk x) ↔
      Ψ (HomotopyCategory.mk (E.app (op ⦋0⦌) (ULift.up x)))) :
    IsIso (liftFullSubcategoryHom E Φ Ψ fun x ↦ (h x).1) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  rw [CategoryTheory.isIso_iff_bijective]
  have hE : Function.Bijective (E.app d) :=
    (CategoryTheory.isIso_iff_bijective _).1 inferInstance
  refine ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩
  · have h' : E.app d (ULift.up a.down.1) = E.app d (ULift.up b.down.1) :=
      congrArg Subtype.val hab
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    exact congrArg ULift.up (Subtype.ext (ULift.up_injective (hE.1 h')))
  · obtain ⟨⟨x⟩, hx⟩ := hE.2 b.1
    refine ⟨ULift.up ⟨x, fun v ↦ (h _).2 ?_⟩, Subtype.ext hx⟩
    have hb := b.2 v
    rw [← hx, ← NatTrans.naturality_apply] at hb
    exact hb

/-- The lift of a full subcategory is isomorphic to the full subcategory of a lifted simplicial set
on the corresponding objects. -/
private def liftFullSubcategoryIso {X : SSet.{v}} {Y : SSet.{max v w}}
    (E : lift.{v, w}.obj X ⟶ Y) [IsIso E]
    (Φ : ObjectProperty X.HomotopyCategory) (Ψ : ObjectProperty Y.HomotopyCategory)
    (h : ∀ x : X _⦋0⦌, Φ (HomotopyCategory.mk x) ↔
      Ψ (HomotopyCategory.mk (E.app (op ⦋0⦌) (ULift.up x)))) :
    lift.{v, w}.obj (fullSubcategory X Φ : SSet.{v}) ≅ (fullSubcategory Y Ψ : SSet.{max v w}) :=
  haveI := isIso_liftFullSubcategoryHom E Φ Ψ h
  asIso (liftFullSubcategoryHom E Φ Ψ fun x ↦ (h x).1)

/-- **Descent of free cocompletions along universe lift.** If the lift of `j : C ⟶ P` to the next
universe freely adjoins the lifted shapes subject to the lifted relations, then `j` freely adjoins
the colimits indexed by `𝒦` subject to `R`. -/
theorem IsFreeCocompletion.of_universeLift {𝒦 : ObjectProperty SSet.{v}} {C P : SSet.{v}}
    {R : DiagramCollection C} (hR : ∀ x ∈ R, 𝒦 x.1) {j : C ⟶ P}
    (h : IsFreeCocompletion (universeLiftShapes.{v, v + 1} 𝒦)
      (universeLiftDiagrams.{v, v + 1} R) (lift.{v, v + 1}.map j)) :
    IsFreeCocompletion 𝒦 R j := by
  have hP : P.Quasicategory := (quasicategory_ulift_iff P).1 h.quasicategory
  have hR' : ∀ x ∈ universeLiftDiagrams.{v, v + 1} R, universeLiftShapes.{v, v + 1} 𝒦 x.1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y.1, hR y hy, ⟨Iso.refl _⟩⟩
  obtain ⟨-, hadm, hj', hEq⟩ := (IsFreeCocompletion.iff_restriction hR').1 h
  have hj : CarriesToColimits R j := (carriesToColimits_universeLift_iff j).1 hj'
  refine (IsFreeCocompletion.iff_restriction hR).2 ⟨hP, ?_, hj, fun D _ hD ↦ ?_⟩
  · intro K hK d
    obtain ⟨q', hq'd, hq'⟩ := hadm (show universeLiftShapes.{v, v + 1} 𝒦 (lift.{v, v + 1}.obj K)
      from ⟨K, hK, ⟨Iso.refl _⟩⟩) (lift.{v, v + 1}.map d)
    refine ⟨descendCone.{v, v + 1} q', ?_,
      (isColimitDiagram_liftCone_iff _).1 (by rw [liftCone_descendCone]; exact hq')⟩
    apply (fullyFaithfulSSetULift.{v, v + 1}).map_injective
    refine (liftCone_diagram.{v, v + 1} _).symm.trans ?_
    rw [liftCone_descendCone]
    exact hq'd
  · let : (lift.{v, v + 1}.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
    have hr' := hEq (lift.{v, v + 1}.obj D) hD.universeLift
    let EP := simplicialULiftExpComparison.{v, v + 1} P D
    let EC := simplicialULiftExpComparison.{v, v + 1} C D
    have : IsIso EP := isIso_simplicialULiftExpComparison P D
    have : IsIso EC := isIso_simplicialULiftExpComparison C D
    have hPv : ∀ x : ((ihom P).obj D) _⦋0⦌,
        PreservesColimitsIndexedBy 𝒦 ((functionSpaceVertexEquiv P D).symm
            (HomotopyCategory.objEquiv (HomotopyCategory.mk x))) ↔
          PreservesColimitsIndexedBy (universeLiftShapes.{v, v + 1} 𝒦)
            ((functionSpaceVertexEquiv _ _).symm (HomotopyCategory.objEquiv
              (HomotopyCategory.mk (EP.app (op ⦋0⦌) (ULift.up x))))) := by
      intro x
      obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv P D).surjective x
      change PreservesColimitsIndexedBy 𝒦 ((functionSpaceVertexEquiv P D).symm
          (functionSpaceVertexEquiv P D f)) ↔
        PreservesColimitsIndexedBy (universeLiftShapes.{v, v + 1} 𝒦)
          ((functionSpaceVertexEquiv _ _).symm
            (EP.app (op ⦋0⦌) (ULift.up (functionSpaceVertexEquiv P D f))))
      rw [simplicialULiftExpComparison_vertex, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact (preservesColimitsIndexedBy_universeLift_iff f).symm
    have hCv : ∀ x : ((ihom C).obj D) _⦋0⦌,
        CarriesToColimits R ((functionSpaceVertexEquiv C D).symm
            (HomotopyCategory.objEquiv (HomotopyCategory.mk x))) ↔
          CarriesToColimits (universeLiftDiagrams.{v, v + 1} R)
            ((functionSpaceVertexEquiv _ _).symm (HomotopyCategory.objEquiv
              (HomotopyCategory.mk (EC.app (op ⦋0⦌) (ULift.up x))))) := by
      intro x
      obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv C D).surjective x
      change CarriesToColimits R ((functionSpaceVertexEquiv C D).symm
          (functionSpaceVertexEquiv C D f)) ↔
        CarriesToColimits (universeLiftDiagrams.{v, v + 1} R)
          ((functionSpaceVertexEquiv _ _).symm
            (EC.app (op ⦋0⦌) (ULift.up (functionSpaceVertexEquiv C D f))))
      rw [simplicialULiftExpComparison_vertex, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact (carriesToColimits_universeLift_iff f).symm
    let eP : lift.{v, v + 1}.obj (functorsPreservingColimits 𝒦 P D : SSet.{v}) ≅
        (functorsPreservingColimits (universeLiftShapes.{v, v + 1} 𝒦) (lift.{v, v + 1}.obj P)
          (lift.{v, v + 1}.obj D) : SSet.{v + 1}) :=
      liftFullSubcategoryIso EP
        (fun x ↦ PreservesColimitsIndexedBy 𝒦
          ((functionSpaceVertexEquiv P D).symm (HomotopyCategory.objEquiv x)))
        (fun x ↦ PreservesColimitsIndexedBy (universeLiftShapes.{v, v + 1} 𝒦)
          ((functionSpaceVertexEquiv _ _).symm (HomotopyCategory.objEquiv x))) hPv
    let eC : lift.{v, v + 1}.obj (functorsCarryingToColimits R D : SSet.{v}) ≅
        (functorsCarryingToColimits (universeLiftDiagrams.{v, v + 1} R)
          (lift.{v, v + 1}.obj D) : SSet.{v + 1}) :=
      liftFullSubcategoryIso EC
        (fun x ↦ CarriesToColimits R
          ((functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x)))
        (fun x ↦ CarriesToColimits (universeLiftDiagrams.{v, v + 1} R)
          ((functionSpaceVertexEquiv _ _).symm (HomotopyCategory.objEquiv x))) hCv
    have eP_ι : eP.hom ≫ (functorsPreservingColimits (universeLiftShapes.{v, v + 1} 𝒦)
        (lift.{v, v + 1}.obj P) (lift.{v, v + 1}.obj D)).ι =
          lift.{v, v + 1}.map (functorsPreservingColimits 𝒦 P D).ι ≫ EP :=
      liftFullSubcategoryHom_ι EP _ _ fun x ↦ (hPv x).1
    have eC_ι : eC.hom ≫ (functorsCarryingToColimits (universeLiftDiagrams.{v, v + 1} R)
        (lift.{v, v + 1}.obj D)).ι =
          lift.{v, v + 1}.map (functorsCarryingToColimits R D).ι ≫ EC :=
      liftFullSubcategoryHom_ι EC _ _ fun x ↦ (hCv x).1
    have hsq : lift.{v, v + 1}.map (freeCocompletionRestriction hR hj D) ≫ eC.hom =
        eP.hom ≫ freeCocompletionRestriction hR' hj' (lift.{v, v + 1}.obj D) := by
      apply (cancel_mono (functorsCarryingToColimits (universeLiftDiagrams.{v, v + 1} R)
        (lift.{v, v + 1}.obj D)).ι).1
      have lhs : (lift.{v, v + 1}.map (freeCocompletionRestriction hR hj D) ≫ eC.hom) ≫
          (functorsCarryingToColimits (universeLiftDiagrams.{v, v + 1} R)
            (lift.{v, v + 1}.obj D)).ι =
          lift.{v, v + 1}.map (functorsPreservingColimits 𝒦 P D).ι ≫ EP ≫
            (pre (lift.{v, v + 1}.map j)).app (lift.{v, v + 1}.obj D) := by
        rw [Category.assoc, eC_ι, ← Category.assoc, ← Functor.map_comp,
          freeCocompletionRestriction_ι, Functor.map_comp, Category.assoc]
        exact congrArg (lift.{v, v + 1}.map (functorsPreservingColimits 𝒦 P D).ι ≫ ·)
          (simplicialULiftExpComparison_pre j D)
      have rhs : (eP.hom ≫ freeCocompletionRestriction hR' hj' (lift.{v, v + 1}.obj D)) ≫
          (functorsCarryingToColimits (universeLiftDiagrams.{v, v + 1} R)
            (lift.{v, v + 1}.obj D)).ι =
          lift.{v, v + 1}.map (functorsPreservingColimits 𝒦 P D).ι ≫ EP ≫
            (pre (lift.{v, v + 1}.map j)).app (lift.{v, v + 1}.obj D) := by
        rw [Category.assoc, freeCocompletionRestriction_ι, ← Category.assoc, eP_ι,
          Category.assoc]
      rw [lhs, rhs]
    have hlift : categoricalEquivalences
        (lift.{v, v + 1}.map (freeCocompletionRestriction hR hj D)) := by
      rw [← categoricalEquivalences.cancel_right_of_respectsIso _ eC.hom, hsq,
        categoricalEquivalences.cancel_left_of_respectsIso]
      exact hr'
    exact (categoricalEquivalences_uliftFunctor_map_iff _).1 hlift

/-- The universal property only depends on the relations through the functors carrying them to
colimit diagrams. -/
theorem IsFreeCocompletion.of_carriesToColimits_iff {𝒦 : ObjectProperty SSet.{v}}
    {C P : SSet.{v}} {R R' : DiagramCollection C} {j : C ⟶ P} (h : IsFreeCocompletion 𝒦 R j)
    (hRR' : ∀ (D : SSet.{v}) [D.Quasicategory] (f : C ⟶ D),
      CarriesToColimits R f ↔ CarriesToColimits R' f) :
    IsFreeCocompletion 𝒦 R' j := by
  refine ⟨h.quasicategory, h.admits, fun D _ hD ↦ ?_⟩
  have hEq : functorsCarryingToColimits R D = functorsCarryingToColimits R' D := by
    unfold functorsCarryingToColimits
    congr 1
    funext x
    exact propext (hRR' D _)
  rw [← hEq]
  exact h.equivalence D hD

/-! ### Essential smallness of ∞-categories generated under colimits -/

/-- The objects isomorphic to the members of a set of vertices. -/
private def isoClosureOf {P : SSet.{w}} (X : Set (P _⦋0⦌)) : ObjectProperty P.HomotopyCategory :=
  fun x ↦ ∃ y ∈ X, Nonempty (x ≅ HomotopyCategory.mk y)

private instance {P : SSet.{w}} (X : Set (P _⦋0⦌)) :
    (isoClosureOf X).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨y, hy, ⟨i⟩⟩ ↦ ⟨y, hy, ⟨e.symm ≪≫ i⟩⟩

private theorem isoClosureOf_mono {P : SSet.{w}} {X Y : Set (P _⦋0⦌)} (h : X ⊆ Y) :
    isoClosureOf X ≤ isoClosureOf Y :=
  fun _ ⟨y, hy, hi⟩ ↦ ⟨y, h hy, hi⟩

private theorem isEssentiallySmall_isoClosureOf {P : SSet.{w}} [P.Quasicategory]
    (hLoc : IsLocallySmallQuasicategory.{v} P) (X : Set (P _⦋0⦌)) [Small.{v} X] :
    IsEssentiallySmallQuasicategory.{v} (fullSubcategory P (isoClosureOf X)).toSSet := by
  refine essentiallySmall_of_small_objectClasses (fun x y _ _ ↦ hLoc x y) ?_
  refine small_subset (s := Set.range fun y : X ↦
    Quotient.mk (isIsomorphicSetoid P.HomotopyCategory) (HomotopyCategory.mk y.1)) ?_
  rintro _ ⟨x, ⟨y, hy, ⟨i⟩⟩, rfl⟩
  exact ⟨⟨y, hy⟩, Quotient.sound ⟨i.symm⟩⟩

/-- Transfinite iteration of an operation on sets. -/
private def stages {α : Type*} (S₀ : Set α) (step : Set α → Set α) (a : Ordinal.{v}) : Set α :=
  (wellFounded_lt (α := Ordinal.{v})).fix (C := fun _ ↦ Set α)
    (fun a rec ↦ S₀ ∪ ⋃ b : Set.Iio a, step (rec b.1 b.2)) a

private theorem stages_eq {α : Type*} (S₀ : Set α) (step : Set α → Set α) (a : Ordinal.{v}) :
    stages S₀ step a = S₀ ∪ ⋃ b : Set.Iio a, step (stages S₀ step b.1) :=
  (wellFounded_lt (α := Ordinal.{v})).fix_eq _ a

private theorem step_stages_subset {α : Type*} (S₀ : Set α) (step : Set α → Set α)
    {a b : Ordinal.{v}} (hab : b < a) : step (stages S₀ step b) ⊆ stages S₀ step a := by
  rw [stages_eq S₀ step a]
  exact Set.subset_union_of_subset_right
    (Set.subset_iUnion (fun c : Set.Iio a ↦ step (stages S₀ step c.1)) ⟨b, hab⟩) _

private theorem stages_mono {α : Type*} (S₀ : Set α) (step : Set α → Set α)
    (hstep : ∀ X, X ⊆ step X) {a b : Ordinal.{v}} (hab : b ≤ a) :
    stages S₀ step b ⊆ stages S₀ step a := by
  rcases hab.lt_or_eq with h | rfl
  · exact (hstep _).trans (step_stages_subset S₀ step h)
  · exact subset_rfl

private theorem small_stages {α : Type*} (S₀ : Set α) (step : Set α → Set α)
    (h₀ : Small.{v} S₀) (hstep : ∀ X : Set α, Small.{v} X → Small.{v} (step X))
    (a : Ordinal.{v}) : Small.{v} (stages S₀ step a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rw [stages_eq]
    have : ∀ b : Set.Iio a, Small.{v} (step (stages S₀ step b.1)) := fun b ↦ hstep _ (ih b.1 b.2)
    infer_instance

/-- **Essential smallness of a generated ∞-category.** Let `P` be a locally `v`-small ∞-category
with the colimits indexed by `𝒦`, generated under these colimits by the objects in the image of
`j : C ⟶ P`, where `C` has a `v`-small set of vertices. Suppose that the shapes in `𝒦` are
represented up to isomorphism by a `v`-small family of degreewise `v`-small simplicial sets with
fewer than `κ` vertices, for a regular cardinal `κ`. Then `P` is essentially `v`-small.

The proof iterates the formation of colimits of representative diagrams `κ` times. -/
theorem IsColimitGenerated.isEssentiallySmallQuasicategory
    {𝒦 : ObjectProperty SSet.{w}} {C P : SSet.{w}} [P.Quasicategory] {j : C ⟶ P}
    (hgen : IsColimitGenerated 𝒦 j) (hP : AdmitsColimitsIndexedBy 𝒦 P)
    (hLoc : IsLocallySmallQuasicategory.{v} P) [Small.{v} (C _⦋0⦌)]
    {I : Type*} [Small.{v} I] (T : I → SSet.{w}) (hT : ∀ i, 𝒦 (T i))
    (hTs : ∀ i, FunctorToTypes.Small.{v} (T i))
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hTκ : ∀ i, HasCardinalLT ((T i) _⦋0⦌) κ)
    (hrep : ∀ K, 𝒦 K → ∃ i, Nonempty (K ≅ T i)) :
    IsEssentiallySmallQuasicategory.{v} P := by
  choose cone hcone hcol using hP
  let rep : (X : Set (P _⦋0⦌)) → (i : I) →
      (hoFunctor ⋙ isomorphismClasses).obj
        ((ihom (T i)).obj (fullSubcategory P (isoClosureOf X) : SSet.{w})) →
        (T i ⟶ (fullSubcategory P (isoClosureOf X) : SSet.{w})) :=
    fun X i z ↦
      (functionSpaceIsoClass_surjective (T i) (fullSubcategory P (isoClosureOf X) : SSet.{w})
        z).choose
  let apex : (X : Set (P _⦋0⦌)) → (i : I) →
      (hoFunctor ⋙ isomorphismClasses).obj
        ((ihom (T i)).obj (fullSubcategory P (isoClosureOf X) : SSet.{w})) → P _⦋0⦌ :=
    fun X i z ↦ colimitConeApex (cone (hT i) (rep X i z ≫ (fullSubcategory P (isoClosureOf X)).ι))
  let step : Set (P _⦋0⦌) → Set (P _⦋0⦌) := fun X ↦ X ∪ ⋃ i, Set.range (apex X i)
  have hstep_le : ∀ X, X ⊆ step X := fun X ↦ Set.subset_union_left
  have hstep_small : ∀ X : Set (P _⦋0⦌), Small.{v} X → Small.{v} (step X) := by
    intro X _
    have hFull := isEssentiallySmall_isoClosureOf hLoc X
    have (i : I) : Small.{v} (Set.range (apex X i)) := by
      have := (isEssentiallySmallQuasicategory_iff_small_isomorphismClasses.1
        (smallFunctor_essentiallySmall (hTs i) hFull)).1
      infer_instance
    infer_instance
  let S₀ : Set (P _⦋0⦌) := Set.range (j.app (op ⦋0⦌))
  let Tinf : Set (P _⦋0⦌) := ⋃ a : Set.Iio κ.ord, stages S₀ step a.1
  have hTinf : Small.{v} Tinf := by
    have (a : Set.Iio κ.ord) := small_stages S₀ step (small_range _) hstep_small a.1
    infer_instance
  have key : ∀ (i : I) (q : simplicialRightCone (T i) ⟶ P), IsColimitDiagram q →
      (∀ k, isoClosureOf Tinf (HomotopyCategory.mk
        ((simplicialRightConeDiagram.app (T i) ≫ q).app (op ⦋0⦌) k))) →
      isoClosureOf Tinf (HomotopyCategory.mk (colimitConeApex q)) := by
    intro i q hq hk
    have hk' : ∀ k, ∃ a : Set.Iio κ.ord, isoClosureOf (stages S₀ step a.1) (HomotopyCategory.mk
        ((simplicialRightConeDiagram.app (T i) ≫ q).app (op ⦋0⦌) k)) := by
      intro k
      obtain ⟨y, hy, hi⟩ := hk k
      obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hy
      exact ⟨a, y, ha, hi⟩
    choose a ha using hk'
    have : Small.{v} ((𝟭 SSet.{w}).obj (T i) _⦋0⦌) := (hTκ i).small
    let β : Ordinal.{v} := ⨆ k, (a k).1
    have hβ : β < κ.ord := by
      refine Ordinal.lift_iSup_lt_of_lt_cof ?_ fun k ↦ (a k).2
      rw [← Ordinal.lift_cof, hκ.cof_ord]
      exact hTκ i
    let X := stages S₀ step β
    have hkX : ∀ k, isoClosureOf X (HomotopyCategory.mk
        ((simplicialRightConeDiagram.app (T i) ≫ q).app (op ⦋0⦌) k)) :=
      fun k ↦ isoClosureOf_mono
        (stages_mono S₀ step hstep_le (Ordinal.le_iSup (fun k ↦ (a k).1) k)) _ (ha k)
    let d' : T i ⟶ (fullSubcategory P (isoClosureOf X) : SSet.{w}) :=
      Subcomplex.lift (simplicialRightConeDiagram.app (T i) ≫ q)
      (range_le_fullSubcategory_of_vertices _ _ hkX)
    have hd' : d' ≫ (fullSubcategory P (isoClosureOf X)).ι =
        simplicialRightConeDiagram.app (T i) ≫ q :=
      Subcomplex.lift_ι _ _
    let z := functionSpaceIsoClass d'
    have hz : functionSpaceIsoClass (rep X i z) = z :=
      (functionSpaceIsoClass_surjective (T i) (fullSubcategory P (isoClosureOf X) : SSet.{w})
        z).choose_spec
    have hhom : AreHomotopic (rep X i z) d' := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hz
    have hbase := hhom.comp_right (fullSubcategory P (isoClosureOf X)).ι
    rw [hd', ← hcone (hT i) (rep X i z ≫ (fullSubcategory P (isoClosureOf X)).ι)] at hbase
    obtain ⟨e⟩ := IsColimitDiagram.nonempty_apex_iso hq (hcol (hT i) _) hbase.symm
    have hβ1 : Order.succ β < κ.ord := (Cardinal.isSuccLimit_ord hκ.aleph0_le).succ_lt hβ
    have hmem : apex X i z ∈ step X := Or.inr (Set.mem_iUnion.2 ⟨i, z, rfl⟩)
    exact ⟨apex X i z, Set.mem_iUnion.2 ⟨⟨Order.succ β, hβ1⟩,
      step_stages_subset S₀ step (Order.lt_succ β) hmem⟩, ⟨e⟩⟩
  have hstable : ∀ K, 𝒦 K → StableUnderColimitsOfShape (isoClosureOf Tinf) K := by
    intro K hK
    obtain ⟨i, ⟨e⟩⟩ := hrep K hK
    refine stableUnderColimitsOfShape_iff.2 fun q hq hk ↦ ?_
    have hn : simplicialRightConeDiagram.app (T i) ≫ simplicialRightConeFunctor.map e.inv ≫ q =
        e.inv ≫ simplicialRightConeDiagram.app K ≫ q := by
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality]
      simp only [Functor.id_map, Category.assoc]
    have hk' : ∀ k, isoClosureOf Tinf (HomotopyCategory.mk
        ((simplicialRightConeDiagram.app (T i) ≫ simplicialRightConeFunctor.map e.inv ≫ q).app
          (op ⦋0⦌) k)) := by
      intro k
      rw [hn]
      exact hk (e.inv.app (op ⦋0⦌) k)
    have h := key i (simplicialRightConeFunctor.map e.inv ≫ q)
      ((isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) q).1 hq) hk'
    rwa [colimitConeApex_rightConeMap] at h
  have hall : ∀ x, isoClosureOf Tinf x := hgen (isoClosureOf Tinf)
    (fun c ↦ ⟨j.app (op ⦋0⦌) c, Set.mem_iUnion.2 ⟨⟨0, hκ.ord_pos⟩, by
      rw [stages_eq]
      exact Or.inl ⟨c, rfl⟩⟩, ⟨Iso.refl _⟩⟩) hstable
  refine isEssentiallySmallQuasicategory_iff_small_isomorphismClasses.2 ⟨?_, hLoc⟩
  refine small_of_surjective (f := fun y : Tinf ↦
    (Quotient.mk (isIsomorphicSetoid P.HomotopyCategory) (HomotopyCategory.mk y.1) :
      (hoFunctor ⋙ isomorphismClasses).obj P)) ?_
  rintro ⟨x⟩
  obtain ⟨y, hy, ⟨i⟩⟩ := hall x
  exact ⟨⟨y, hy⟩, Quotient.sound ⟨i.symm⟩⟩

/-! ### Free cocompletions of large ∞-categories -/

private theorem isLocallySmall_fullSubcategory {X : SSet.{w}} [X.Quasicategory]
    (hX : IsLocallySmallQuasicategory.{v} X) (Φ : ObjectProperty X.HomotopyCategory) :
    IsLocallySmallQuasicategory.{v} (fullSubcategory X Φ : SSet.{w}) :=
  IsLocallySmallQuasicategory.of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι Φ) hX

/-! ### Representatives of simplicial sets of bounded size -/

/-- A simplicial set whose sets of simplices are subsets of a fixed type `Z`. -/
private structure ShapeData (Z : Type w) where
  simplices : SimplexCategoryᵒᵖ → Set Z
  map : ∀ {a b : SimplexCategoryᵒᵖ}, (a ⟶ b) → simplices a → simplices b
  map_id : ∀ a x, map (𝟙 a) x = x
  map_comp : ∀ {a b c : SimplexCategoryᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) x,
    map (f ≫ g) x = map g (map f x)

/-- The simplicial set described by `ShapeData`. -/
private def ShapeData.toSSet {Z : Type w} (d : ShapeData Z) : SSet.{w} where
  obj a := d.simplices a
  map f := TypeCat.ofHom (d.map f)
  map_id a := by
    apply ConcreteCategory.hom_ext
    intro x
    exact d.map_id a x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact d.map_comp f g x

/-- A simplicial set with fewer than `κ` simplices in each degree is isomorphic to one whose
simplices are subsets of a fixed type of cardinality `κ`. -/
private theorem exists_iso_shapeData {K : SSet.{w}} {κ : Cardinal.{w}}
    (hK : ∀ a, HasCardinalLT (K.obj a) κ) : ∃ d : ShapeData κ.out, Nonempty (K ≅ d.toSSet) := by
  have he : ∀ a, Nonempty (K.obj a ↪ κ.out) := fun a ↦ by
    rw [← Cardinal.le_def, Cardinal.mk_out]
    have h := hK a
    simp only [HasCardinalLT, Cardinal.lift_id] at h
    exact h.le
  let E : ∀ a, K.obj a ≃ Set.range (he a).some := fun a ↦
    Equiv.ofInjective _ (he a).some.injective
  let d : ShapeData κ.out :=
    { simplices := fun a ↦ Set.range (he a).some
      map := fun f x ↦ E _ (K.map f ((E _).symm x))
      map_id := fun a x ↦ by simp
      map_comp := fun f g x ↦ by simp }
  refine ⟨d, ⟨NatIso.ofComponents (fun a ↦ (E a).toIso) fun {a b} f ↦ ?_⟩⟩
  apply ConcreteCategory.hom_ext
  intro y
  change E b (K.map f y) = E b (K.map f ((E a).symm (E a y)))
  rw [Equiv.symm_apply_apply]

/-- A `u`-small type has cardinality less than `univ.{u, u + 1}`. -/
private theorem hasCardinalLT_univ_of_small (X : Type (u + 1)) [Small.{u} X] :
    HasCardinalLT X Cardinal.univ.{u, u + 1} := by
  have h := Cardinal.small_iff_lift_mk_lt_univ.{u + 1, u}.1 (inferInstance : Small.{u} X)
  simpa only [HasCardinalLT, Cardinal.lift_id] using h

/-- **Free cocompletions descend to the universe of `C`.** Let `C : SSet.{u + 1}`, let the shapes
in `𝒦` have fewer than `κ` simplices in each degree and let `R` consist of diagrams with shapes in
`𝒦`. A locally `(u + 1)`-small free cocompletion of the lift of `C` to `SSet.{u + 2}` yields a free
cocompletion of `C` in `SSet.{u + 1}`. -/
theorem IsFreeCocompletion.exists_universeDescent {C : SSet.{u + 1}}
    {𝒦 : ObjectProperty SSet.{u + 1}} {κ : Cardinal.{u + 1}}
    (h𝒦 : ∀ K, 𝒦 K → ∀ n, HasCardinalLT (K.obj n) κ)
    {R : DiagramCollection C} (hR : ∀ x ∈ R, 𝒦 x.1) {P : SSet.{u + 2}}
    {j : lift.{u + 1, u + 2}.obj C ⟶ P}
    (h : IsFreeCocompletion (universeLiftShapes.{u + 1, u + 2} 𝒦)
      (universeLiftDiagrams.{u + 1, u + 2} R) j)
    (hLoc : IsLocallySmallQuasicategory.{u + 1} P) :
    ∃ (P₀ : SSet.{u + 1}) (j₀ : C ⟶ P₀), IsFreeCocompletion 𝒦 R j₀ := by
  let : P.Quasicategory := h.quasicategory
  have hess : IsEssentiallySmallQuasicategory.{u + 1} P := by
    have : Small.{u + 1} ((lift.{u + 1, u + 2}.obj C) _⦋0⦌) := Small.mk' Equiv.ulift
    have hκ : Cardinal.aleph0 ≤ max κ Cardinal.aleph0 := le_max_right _ _
    refine h.isColimitGenerated.isEssentiallySmallQuasicategory h.admits hLoc
      (I := {d : ShapeData κ.out // universeLiftShapes.{u + 1, u + 2} 𝒦
        (lift.{u + 1, u + 2}.obj d.toSSet)})
      (fun i ↦ lift.{u + 1, u + 2}.obj i.1.toSSet) (fun i ↦ i.2)
      (fun i n ↦ inferInstanceAs (Small.{u + 1} (ULift.{u + 2} (i.1.simplices n))))
      (Cardinal.isRegular_succ hκ) (fun i ↦ ?_) ?_
    · refine (hasCardinalLT_iff_of_equiv Equiv.ulift _).2 ?_
      change HasCardinalLT (i.1.simplices (op ⦋0⦌)) _
      simp only [HasCardinalLT, Cardinal.lift_id]
      refine lt_of_le_of_lt ?_ (Order.lt_succ_of_not_isMax (not_isMax _))
      exact ((Cardinal.mk_subtype_le _).trans (Cardinal.mk_out κ).le).trans (le_max_left _ _)
    · rintro K ⟨K₁, hK₁, ⟨e⟩⟩
      obtain ⟨d, ⟨e₁⟩⟩ := exists_iso_shapeData (h𝒦 K₁ hK₁)
      exact ⟨⟨d, K₁, hK₁, ⟨lift.{u + 1, u + 2}.mapIso e₁.symm⟩⟩,
        ⟨e ≪≫ lift.{u + 1, u + 2}.mapIso e₁⟩⟩
  obtain ⟨Q, f, hf⟩ := (isEssentiallySmallQuasicategory_iff_exists_ulift P).1 hess
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Q.1).Quasicategory :=
    (quasicategory_ulift_iff _).2 Q.2
  obtain ⟨g, hg₁, hg₂⟩ :=
    (categoricalEquivalences_iff_exists_inverse f).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).1 hf)
  have hg : categoricalEquivalences g :=
    (categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hg₂, hg₁⟩
  let j₀ : C ⟶ Q.1 := (fullyFaithfulSSetULift.{u + 1, u + 2}).preimage (j ≫ g)
  have hj₀ : lift.{u + 1, u + 2}.map j₀ = j ≫ g :=
    (fullyFaithfulSSetULift.{u + 1, u + 2}).map_preimage _
  have h' : IsFreeCocompletion (universeLiftShapes.{u + 1, u + 2} 𝒦)
      (universeLiftDiagrams.{u + 1, u + 2} R) (lift.{u + 1, u + 2}.map j₀) := by
    rw [hj₀]
    exact h.comp_categoricalEquivalences hg
  exact ⟨Q.1, j₀, IsFreeCocompletion.of_universeLift hR h'⟩

/-- A chosen shape of `𝒦` isomorphic to the simplicial set described by `d`, if there is one. -/
private def shapeRep {Z : Type w} (𝒦 : ObjectProperty SSet.{w}) (d : ShapeData Z) : SSet.{w} := by
  classical
  exact if h : ∃ K, 𝒦 K ∧ Nonempty (K ≅ d.toSSet) then h.choose else d.toSSet

private theorem exists_shapeRep {𝒦 : ObjectProperty SSet.{w}} {K : SSet.{w}} (hK : 𝒦 K)
    {κ : Cardinal.{w}} (hb : ∀ n, HasCardinalLT (K.obj n) κ) :
    ∃ d : ShapeData κ.out, 𝒦 (shapeRep 𝒦 d) ∧ Nonempty (shapeRep 𝒦 d ≅ K) := by
  obtain ⟨d, ⟨e⟩⟩ := exists_iso_shapeData hb
  have h : ∃ K', 𝒦 K' ∧ Nonempty (K' ≅ d.toSSet) := ⟨K, hK, ⟨e⟩⟩
  refine ⟨d, ?_, ?_⟩
  · unfold shapeRep
    split
    · next h' => exact h'.choose_spec.1
    · next h' => exact absurd h h'
  · unfold shapeRep
    split
    · next h' => exact ⟨h'.choose_spec.2.some ≪≫ e.symm⟩
    · next h' => exact absurd h h'

/-- **HTT Proposition 5.3.6.2 for large ∞-categories and Definition 5.3.6.5.** Let `𝒦 ≤ 𝒦'` be
classes of simplicial sets with fewer than `κ` simplices in each degree, for some cardinal `κ`, and
let `C : SSet.{u + 1}` be a not necessarily small ∞-category. Then the colimits indexed by `𝒦'`
can be adjoined freely to `C`, subject to the relation that the `𝒦`-indexed colimit diagrams of
`C` stay colimit diagrams, without leaving the universe of `C`. This is `C ↦ P_𝒦^{𝒦'}(C)` of
HTT Definition 5.3.6.5. -/
theorem exists_isFreeCocompletion_colimitDiagramsIndexedBy {𝒦 𝒦' : ObjectProperty SSet.{u + 1}}
    (hK : 𝒦 ≤ 𝒦') {κ : Cardinal.{u + 1}} (h𝒦' : ∀ K, 𝒦' K → ∀ n, HasCardinalLT (K.obj n) κ)
    (C : SSet.{u + 1}) [C.Quasicategory] :
    ∃ (P : SSet.{u + 1}) (j : C ⟶ P), IsFreeCocompletion 𝒦' (colimitDiagramsIndexedBy 𝒦 C) j := by
  let R := colimitDiagramsIndexedBy 𝒦 C
  let R₀ : DiagramCollection C := {x | x ∈ R ∧ ∃ d : ShapeData κ.out, x.1 = shapeRep 𝒦 d}
  have hR₀ : ∀ x ∈ R₀, 𝒦' x.1 := fun x hx ↦ hK _ hx.1.1
  have hsmall : Small.{u + 1} R₀ := by
    let F : (Σ d : ShapeData κ.out, simplicialRightCone (shapeRep 𝒦 d) ⟶ C) →
        Σ K : SSet.{u + 1}, simplicialRightCone K ⟶ C := fun y ↦ ⟨shapeRep 𝒦 y.1, y.2⟩
    have : Small.{u + 1} (Set.range F) := small_range.{u + 1} F
    refine small_subset (s := Set.range F) ?_
    rintro ⟨K, p⟩ ⟨-, K₀, hK₀⟩
    change K = shapeRep 𝒦 K₀ at hK₀
    subst hK₀
    exact ⟨⟨K₀, p⟩, rfl⟩
  have hcarry : ∀ (D : SSet.{u + 1}) [D.Quasicategory] (f : C ⟶ D),
      CarriesToColimits R₀ f ↔ CarriesToColimits R f := by
    intro D _ f
    refine ⟨fun h K p hp ↦ ?_, fun h K p hp ↦ h p hp.1⟩
    obtain ⟨K₀, hK₀, ⟨e⟩⟩ := exists_shapeRep (𝒦 := 𝒦) hp.1 (h𝒦' K (hK K hp.1))
    have hp' : IsColimitDiagram (simplicialRightConeFunctor.map e.hom ≫ p) :=
      (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) p).1 hp.2
    have h' := h (simplicialRightConeFunctor.map e.hom ≫ p) ⟨⟨hK₀, hp'⟩, K₀, rfl⟩
    rw [Category.assoc] at h'
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) (p ≫ f)).2 h'
  let 𝒦A := universeLiftShapes.{u + 1, u + 2} 𝒦'
  let RA := universeLiftDiagrams.{u + 1, u + 2} R₀
  have h𝒦A : ∀ K, 𝒦A K → FunctorToTypes.Small.{u + 1} K := by
    rintro K ⟨K', -, ⟨e⟩⟩
    have : FunctorToTypes.Small.{u + 1} (lift.{u + 1, u + 2}.obj K') :=
      fun _ ↦ small_of_injective ULift.down_injective
    exact fun n ↦ small_of_injective ((e ≪≫ Iso.refl _).app n).toEquiv.injective
  have hRA : ∀ x ∈ RA, 𝒦A x.1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y.1, hR₀ y hy, ⟨Iso.refl _⟩⟩
  have : Small.{u + 1} RA := by
    refine small_subset (s := Set.range fun y : R₀ ↦
      (⟨lift.{u + 1, u + 2}.obj y.1.1, liftCone.{u + 1, u + 2} y.1.2⟩ :
        Σ K : SSet.{u + 2}, simplicialRightCone K ⟶ lift.{u + 1, u + 2}.obj C)) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨S, hs, hS⟩ := exists_presentsRelations (A := C) RA fun x hx ↦ h𝒦A _ (hRA x hx)
  have := hs
  obtain ⟨L, hL, hsat⟩ := exists_reflector (A := C) S
  have hbig := hS.isFreeCocompletion h𝒦A hRA hL hsat
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  obtain ⟨P, j, hj⟩ := IsFreeCocompletion.exists_universeDescent (fun K hK' ↦ h𝒦' K hK') hR₀
    hbig (isLocallySmall_fullSubcategory
      (isLocallySmall_fullSubcategory (fun x y ↦ locallySmall_printedPresheaves C x y) _) _)
  exact ⟨P, j, hj.of_carriesToColimits_iff hcarry⟩

/-- `exists_isFreeCocompletion_colimitDiagramsIndexedBy` for classes of degreewise `u`-small
simplicial sets. -/
theorem exists_isFreeCocompletion_colimitDiagramsIndexedBy_of_small
    {𝒦 𝒦' : ObjectProperty SSet.{u + 1}} (hK : 𝒦 ≤ 𝒦')
    (h𝒦' : ∀ K, 𝒦' K → FunctorToTypes.Small.{u} K) (C : SSet.{u + 1}) [C.Quasicategory] :
    ∃ (P : SSet.{u + 1}) (j : C ⟶ P), IsFreeCocompletion 𝒦' (colimitDiagramsIndexedBy 𝒦 C) j :=
  exists_isFreeCocompletion_colimitDiagramsIndexedBy hK
    (fun K hK' n ↦ @hasCardinalLT_univ_of_small (K.obj n) (h𝒦' K hK' n)) C

end

namespace CocompletionInclusionAdjoint

noncomputable section

/-- Every `C ∈ Ĉat_∞^{𝒦}` has a free cocompletion `P_𝒦^{𝒦'}(C) ∈ Ĉat_∞^{𝒦'}` in the same
universe, when the sizes of the shapes in `𝒦'` are bounded by a cardinal. -/
theorem exists_isFreeCocompletion_colimitQuasicategory {𝒦 𝒦' : ObjectProperty SSet.{u + 1}}
    (hK : 𝒦 ≤ 𝒦') (h𝒦' : ∃ κ : Cardinal.{u + 1}, ∀ K, 𝒦' K → ∀ n, HasCardinalLT (K.obj n) κ)
    (C : ColimitQuasicategory 𝒦) :
    ∃ (P : ColimitQuasicategory 𝒦') (j : C.1.1 ⟶ P.1.1),
      IsFreeCocompletion 𝒦' (colimitDiagramsIndexedBy 𝒦 C.1.1) j := by
  let : C.1.1.Quasicategory := C.1.2
  obtain ⟨κ, hκ⟩ := h𝒦'
  obtain ⟨P, j, hj⟩ := exists_isFreeCocompletion_colimitDiagramsIndexedBy hK hκ C.1.1
  exact ⟨⟨⟨P, hj.quasicategory⟩, hj.admits⟩, j, hj⟩

/-- **HTT Corollary 5.3.6.10 for classes of shapes of bounded size.** Let `𝒦 ≤ 𝒦'` be classes of
simplicial sets such that, for some cardinal `κ`, every member of `𝒦'` (hence, through `hK`,
every member of `𝒦`) has fewer than `κ` simplices in each degree. The inclusion
`Ĉat_∞^{𝒦'} ⊆ Ĉat_∞^{𝒦}` of not necessarily small ∞-categories admits a left adjoint `L`, which
carries each `C ∈ Ĉat_∞^{𝒦}` to an object equivalent to every free cocompletion
`P_𝒦^{𝒦'}(C)` of `C`. The not necessarily small ∞-categories are the quasicategories in
`SSet.{u + 1}`, as in HTT §1.2.15. -/
theorem exists_leftAdjoint_catInfinityColimitInclusion_of_bounded
    {𝒦 𝒦' : ObjectProperty SSet.{u + 1}} (hK : 𝒦 ≤ 𝒦')
    (h𝒦' : ∃ κ : Cardinal.{u + 1}, ∀ K, 𝒦' K → ∀ n, HasCardinalLT (K.obj n) κ) :
    ∃ L : catInfinityColimit 𝒦 ⟶ catInfinityColimit 𝒦',
      IsQuasicategoryLeftAdjoint L (catInfinityColimitInclusion hK) ∧
      ∀ (C : ColimitQuasicategory 𝒦) (P : ColimitQuasicategory 𝒦') (j : C.1.1 ⟶ P.1.1),
        IsFreeCocompletion 𝒦' (colimitDiagramsIndexedBy 𝒦 C.1.1) j →
          Nonempty
            (SSet.HomotopyCategory.mk
                (L.app (op ⦋0⦌)
                  ((coherentNerveVertexEquiv (catInfinityColimitSimplicial 𝒦)).symm C)) ≅
              SSet.HomotopyCategory.mk
                ((coherentNerveVertexEquiv (catInfinityColimitSimplicial 𝒦')).symm P)) :=
  exists_leftAdjoint_catInfinityColimitInclusion hK
    (exists_isFreeCocompletion_colimitQuasicategory hK h𝒦')

/-- **HTT Corollary 5.3.6.10 for classes of small shapes.** The special case of
`exists_leftAdjoint_catInfinityColimitInclusion_of_bounded` where every member of `𝒦'` (hence,
through `hK`, every member of `𝒦`) is degreewise `u`-small; the bound is `univ.{u, u + 1}`. -/
theorem exists_leftAdjoint_catInfinityColimitInclusion_of_small
    {𝒦 𝒦' : ObjectProperty SSet.{u + 1}} (hK : 𝒦 ≤ 𝒦')
    (h𝒦' : ∀ K, 𝒦' K → FunctorToTypes.Small.{u} K) :
    ∃ L : catInfinityColimit 𝒦 ⟶ catInfinityColimit 𝒦',
      IsQuasicategoryLeftAdjoint L (catInfinityColimitInclusion hK) ∧
      ∀ (C : ColimitQuasicategory 𝒦) (P : ColimitQuasicategory 𝒦') (j : C.1.1 ⟶ P.1.1),
        IsFreeCocompletion 𝒦' (colimitDiagramsIndexedBy 𝒦 C.1.1) j →
          Nonempty
            (SSet.HomotopyCategory.mk
                (L.app (op ⦋0⦌)
                  ((coherentNerveVertexEquiv (catInfinityColimitSimplicial 𝒦)).symm C)) ≅
              SSet.HomotopyCategory.mk
                ((coherentNerveVertexEquiv (catInfinityColimitSimplicial 𝒦')).symm P)) :=
  exists_leftAdjoint_catInfinityColimitInclusion_of_bounded hK
    ⟨Cardinal.univ.{u, u + 1}, fun K hK' n ↦
      @hasCardinalLT_univ_of_small (K.obj n) (h𝒦' K hK' n)⟩

end

end CocompletionInclusionAdjoint

end HigherToposTheory
