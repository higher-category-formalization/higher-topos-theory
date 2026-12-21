module

public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
public import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter5.AdjointColimitPreservation

/-!
# Reflection of limits and pullbacks

A full subcategory reflects a specified limit cone. A fully faithful map of
quasicategories therefore reflects limits by factoring through its full vertex
image. In HTT Proposition 6.2.1.1 this applies to the fully faithful right
adjoint of a localization.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal boundaryLastVertex)
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open PointwiseKanExtension
noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem isInfinityLimit_of_fullSubcategory {K C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory)
    (p : K ⟶ (fullSubcategory C P : SSet.{u}))
    (c : (simplicialOvercategory p) _⦋0⦌)
    (hc : IsInfinityLimit (p ≫ (fullSubcategory C P).ι)
      ((simplicialOvercategoryPostcomp p (fullSubcategory C P).ι).app (op ⦋0⦌) c)) :
    IsInfinityLimit p c := by
  let i := (fullSubcategory C P).ι
  let e := fullSubcategoryLinkIso P p
  rw [IsInfinityLimit] at hc ⊢
  intro n f hf
  let post := simplicialOvercategoryPostcomp p i
  let proj := simplicialOvercategoryProjection (p ≫ i)
  obtain ⟨g, hg⟩ := hc n (f ≫ post) (by
    change post.app (op ⦋0⦌) (f.app (op ⦋0⦌) (boundaryLastVertex n)) = _
    rw [hf])
  have hr : SSet.Subcomplex.range (g ≫ proj) ≤ fullSubcategory C P := by
    apply range_le_fullSubcategory_of_boundary
    intro t
    have ht : (g ≫ proj).app (op ⦋0⦌) t.val =
        (f ≫ simplicialOvercategoryProjection p ≫ i).app (op ⦋0⦌) t := by
      have he := congrArg (· ≫ proj) hg
      rw [Category.assoc, Category.assoc, simplicialOvercategoryPostcomp_projection] at he
      exact ConcreteCategory.congr_hom (congr_app he (op ⦋0⦌)) t
    rw [ht]
    exact (mem_fullSubcategory_obj_zero P _).1
      ((f ≫ simplicialOvercategoryProjection p).app (op ⦋0⦌) t).property
  let g' := SSet.Subcomplex.lift (g ≫ proj) hr
  have hg' : g' ≫ i = g ≫ proj := SSet.Subcomplex.lift_ι _ _
  let h : Δ[n + 1] ⟶ relativeLink i (p ≫ i) := pullback.lift g g' hg'.symm
  refine ⟨h ≫ e.inv, ?_⟩
  rw [← Category.assoc, Iso.comp_inv_eq]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.assoc,
      fullSubcategoryLinkIso_hom_fst, hg]
  · rw [Category.assoc, pullback.lift_snd, Category.assoc,
      fullSubcategoryLinkIso_hom_projection]
    apply (cancel_mono i).1
    rw [Category.assoc, Category.assoc, hg',
      ← Category.assoc (∂Δ[n + 1]).ι g proj, hg, Category.assoc]
    exact congrArg (f ≫ ·) (simplicialOvercategoryPostcomp_projection p i)

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_of_fullSubcategory {K C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory)
    (q : simplicialLeftCone K ⟶ (fullSubcategory C P : SSet.{u}))
    (hq : IsLimitDiagram (q ≫ (fullSubcategory C P).ι)) : IsLimitDiagram q := by
  let i := (fullSubcategory C P).ι
  let p := simplicialJoinInr Δ[0] K ≫ q
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let d := (simplicialOvercategoryPostcomp p i).app (op ⦋0⦌) c
  have hc : (simplicialOvercategoryVertexEquiv p c).val = q := by
    rw [Equiv.apply_symm_apply]
  have hd : (simplicialOvercategoryVertexEquiv (p ≫ i) d).val = q ≫ i := by
    have hy : SSet.yonedaEquiv.symm d =
        SSet.yonedaEquiv.symm c ≫ simplicialOvercategoryPostcomp p i := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [simplicialOvercategoryVertexEquiv_apply_val, hy, simplicialOvercategoryHomEquiv_postcomp,
      ← simplicialOvercategoryVertexEquiv_apply_val, hc]
  rw [← hc]
  apply (isInfinityLimit_iff_isLimitDiagram p c).1
  apply isInfinityLimit_of_fullSubcategory P p c
  change IsInfinityLimit (p ≫ i) d
  rw [isInfinityLimit_iff_isLimitDiagram (p ≫ i) d, hd]
  exact hq

/-- A fully faithful map reflects the limit property of an actual joined cone. -/
theorem isLimitDiagram_of_fullyFaithful {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : SimplicialMap.IsFullyFaithful f)
    (q : simplicialLeftCone K ⟶ C) (hq : IsLimitDiagram (q ≫ f)) : IsLimitDiagram q := by
  have hg := (isCategoricalEquivalence_toFullVertexImage_iff f).2 hf
  apply (isLimitDiagram_comp_iff_of_isCategoricalEquivalence hg q).1
  let P : ObjectProperty D.HomotopyCategory :=
    fun y ↦ SSet.HomotopyCategory.objEquiv y ∈ Set.range (f.app (op ⦋0⦌))
  apply isLimitDiagram_of_fullSubcategory P
  change IsLimitDiagram ((q ≫ toFullVertexImage f) ≫ (fullVertexImage f).ι)
  have he : (q ≫ toFullVertexImage f) ≫ (fullVertexImage f).ι = q ≫ f :=
    (Category.assoc q (toFullVertexImage f) (fullVertexImage f).ι).trans
      (congrArg (q ≫ ·) (toFullVertexImage_ι f))
  exact he.symm ▸ hq

/-- A fully faithful map reflects the pullback property of an actual square. -/
theorem isPullbackSquare_of_fullyFaithful {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : SimplicialMap.IsFullyFaithful f)
    (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (hs : IsPullbackSquare (s ≫ f)) :
    IsPullbackSquare s := by
  apply isLimitDiagram_of_fullyFaithful hf
  simpa only [IsPullbackSquare, Category.assoc] using hs

/-- In a localization, the actual image square under the left adjoint is a
pullback as soon as its image under the composite with the fully faithful right
adjoint is a pullback. -/
theorem isPullbackSquare_image_of_localization_composite {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {G : D ⟶ C}
    (hG : SimplicialMap.IsFullyFaithful G)
    (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (hs : IsPullbackSquare (s ≫ (L ≫ G))) :
    IsPullbackSquare (s ≫ L) :=
  isPullbackSquare_of_fullyFaithful hG (s ≫ L) (by simpa only [Category.assoc] using hs)

end
end HigherToposTheory
