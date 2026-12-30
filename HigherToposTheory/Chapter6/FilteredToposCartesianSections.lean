module

public import HigherToposTheory.Chapter6.FilteredToposCartesianSections.ToposExactness
public import HigherToposTheory.Chapter6.FilteredToposCartesianSections.LocalizationIntersection
public import HigherToposTheory.Chapter6.FilteredToposCartesianSections.CofinalRightKan
public import HigherToposTheory.Chapter6.FilteredToposCartesianSections.CofinalRightKanAccessibility

import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.CartesianSectionColimits
import HigherToposTheory.Chapter5.ColimitDiagramRestriction
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.SiftedColimitProducts
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.SliceTopoi
import all HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import all HigherToposTheory.Chapter7.FunctorFilteredColimits

/-!
# Cartesian sections of a filtered topos fibration (HTT Proposition 6.3.3.3)

This module proves
[HTT Proposition 6.3.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=623)
(April 9, 2017, printed p. 605) unconditionally:

> Let `A` be a `u`-small filtered partially ordered set (nonempty and directed) and let
> `p : X ⟶ nerve A` be a topos fibration. Let `C = sectionSpace p (𝟙 (nerve A))` be the
> ∞-category of sections of `p` and let `C₀ = cartesianSections p ⊆ C` be the full subcategory
> spanned by the Cartesian sections of `p`. Then `C₀` is an accessible left exact localization of
> `C`.

## Architecture

1. **Exactness & accessibility in ∞-topoi** (`FilteredToposCartesianSections.ToposExactness`):
   proves small limits in ∞-topoi, HTT Example 7.3.4.7 (`IsInfinityTopos.hasLeftExactFilteredColimits`),
   exchange of `τ`-filtered colimits and `τ`-small limits, compactness of objects, and uniform
   accessibility of right adjoints between ∞-topoi.
2. **Intersection of accessible left exact localizations — HTT Lemma 6.3.3.4**
   (`FilteredToposCartesianSections.LocalizationIntersection`):
   proves that a `u`-small intersection of replete accessible left exact localizations of any
   quasicategory admitting `u`-small colimits, finite limits, and left exact filtered colimits is
   an accessible left exact localization (`exists_accessibleLeftExactLocalization_iInter`), and is an
   ∞-topos whenever the ambient quasicategory is an ∞-topos
   (`isInfinityTopos_iInter_accessibleLeftExactLocalizations`).
3. **Cofinal right Kan extension localizations — Steps (a)–(b)**
   (`FilteredToposCartesianSections.CofinalRightKan`,
   `FilteredToposCartesianSections.CofinalRightKanAccessibility`):
   for every subset `B ⊆ A`, `pointwiseRightKanObjects p B` is a replete accessible left exact
   localization of `sectionSpace p (𝟙 (nerve A))`, and a section is Cartesian if and only if it
   lies in `pointwiseRightKanObjects p B` for every cofinal subset `B ⊆ A`.
4. **Assembly (this file)**:
   - `hasLeftExactFilteredColimits_sectionSpace`: filtered colimits in `sectionSpace p (𝟙 S)` are
     left exact (checked fiberwise via HTT Proposition 5.1.2.2 and its dual).
   - `exists_accessibleLeftExactLocalization_cartesianSections` (**HTT Proposition 6.3.3.3**):
     combines Steps (a), (b), and Lemma 6.3.3.4 over the `u`-small family of cofinal subsets of `A`.
   - `isReflectiveSubcategory_cartesianSections_filteredTopos`,
     `isInfinityTopos_cartesianSections_of_isInfinityTopos_sectionSpace`, and
     `exists_geometricMorphism_cartesianSectionsEvaluation_of_sectionSpaceTopos` (connecting directly
     to `FilteredToposEvaluation.exists_geometricMorphism_cartesianSectionsEvaluation_of_localization`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (sectionSpace)
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open HigherToposTheory.PointwiseKanExtension (quasicategory_sectionSpace_of_innerFibration)
open HigherToposTheory.FunctorFilteredColimits
open scoped Simplicial

universe u

namespace HigherToposTheory.FilteredToposCartesianSections

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Filtered colimits in the section quasicategory `sectionSpace p (𝟙 S)` of any topos fibration
`p : X ⟶ S` are left exact. -/
theorem hasLeftExactFilteredColimits_sectionSpace
    {X S : SSet.{u + 1}} {p : X ⟶ S} (hp : IsToposFibration.{u, u + 1} p) :
    HasLeftExactFilteredColimits.{u + 1, u} (sectionSpace p (𝟙 S)) := by
  let C := sectionSpace p (𝟙 S)
  let : InnerFibration p := hp.isCartesian.innerFibration
  let : C.Quasicategory := quasicategory_sectionSpace_of_innerFibration p (𝟙 S)
  have hCCol : AdmitsSmallColimits.{u, u + 1} C := admitsSmallColimits_sectionSpace hp
  have hCFin : AdmitsFiniteColimits C.op :=
    hp.isCocartesian.admitsFiniteColimits_op_sectionSpace p fun s ↦
      (hp.fiberTopos s).admitsFiniteColimits_op
  intro I _ hI
  let : FunctorToTypes.Small.{u} ((𝟭 SSet).obj I) := ‹_›
  obtain ⟨s, hs⟩ := exists_colimitDiagramSection_of_colimits (K := I) (X := C) (fun d ↦ hCCol d)
  let J := simplicialRightCone I
  let : ((ihom I).obj C).Quasicategory := functorSimplicialSet_quasicategory I C
  refine ⟨⟨s, hs, ?_⟩⟩
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteLimits_functor I C hCFin) _).2 fun K _ q hq ↦ ?_
  refine (hp.isCocartesian.isLimitDiagram_sectionSpace_iff p (q ≫ colimitFunctorFromSection s)
    fun v ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      (hp.fiberTopos v).admitsFiniteColimits_op K _).2 fun v ↦ ?_
  let F := pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) v)
  let : F.Quasicategory := (hp.fiberTopos v).quasicategory
  have hFFin : AdmitsFiniteColimits F.op := (hp.fiberTopos v).admitsFiniteColimits_op
  let ev : C ⟶ F := strictFiberSectionEvaluation p v
  let : ((ihom I).obj F).Quasicategory := functorSimplicialSet_quasicategory I F
  obtain ⟨M⟩ := IsInfinityTopos.hasLeftExactFilteredColimits (hp.fiberTopos v) I hI
  -- Compare `colimitFunctorFromSection s ≫ ev` with `(ihom I).map ev ≫ colimitFunctorFromSection M.chooseCone`.
  let g : (ihom I).obj C ⟶ (ihom J).obj F :=
    s ≫ (colimitDiagrams I C).ι ≫ (ihom J).map ev
  let r : J ⟶ (ihom ((ihom I).obj C)).obj F := transposeFamily g
  have hr (x : ((ihom I).obj C) _⦋0⦌) : IsColimitDiagram (r ≫ evalAtVertex x F) := by
    dsimp only [r, g]
    rw [transposeFamily_apply, ← diagramVertexEquiv_eq]
    have hx : functorSimplicialSetVertexEquiv J F
        ((s ≫ (colimitDiagrams I C).ι ≫ (ihom J).map ev).app (op ⦋0⦌) x) =
        functorSimplicialSetVertexEquiv J C
          ((s ≫ (colimitDiagrams I C).ι).app (op ⦋0⦌) x) ≫ ev := by
      rw [← Category.assoc]
      exact (vertexEquiv_post (A := J)
        ((s ≫ (colimitDiagrams I C).ι).app (op ⦋0⦌) x) ev).symm
    change IsColimitDiagram (functorSimplicialSetVertexEquiv J F
      ((s ≫ (colimitDiagrams I C).ι ≫ (ihom J).map ev).app (op ⦋0⦌) x))
    rw [hx]
    have hcCol : IsColimitDiagram
        (functorSimplicialSetVertexEquiv J C ((s ≫ (colimitDiagrams I C).ι).app (op ⦋0⦌) x)) :=
      (mem_colimitDiagrams_vertex _).1 (s.app (op ⦋0⦌) x).property
    exact (IsCartesianFibration.isColimitDiagram_sectionSpace_iff p hp.isCartesian _ fun w ↦ by
      let : (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) w)).Quasicategory :=
        (hp.fiberTopos w).quasicategory
      obtain ⟨cw, hcwBase, hcwCol⟩ :=
        HigherToposTheory.IsInfinityTopos.admitsSmallColimits.{u, u + 1} (hp.fiberTopos w)
          (simplicialRightConeDiagram.app I ≫
            functorSimplicialSetVertexEquiv J C ((s ≫ (colimitDiagrams I C).ι).app (op ⦋0⦌) x) ≫
            strictFiberSectionEvaluation p w)
      exact ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨cw, hcwBase⟩,
        (isInfinityColimit_iff_isColimitDiagram _ _).2
          (by simpa only [Equiv.apply_symm_apply] using hcwCol)⟩).1 hcCol v
  have hbase : transposeFamily (simplicialRightConeDiagram.app I ≫ r) = (ihom I).map ev := by
    rw [transposeFamily_pre, transposeFamily_twice]
    dsimp only [g]
    have hnat : (ihom J).map ev ≫ (MonoidalClosed.pre (simplicialRightConeDiagram.app I)).app F =
        (MonoidalClosed.pre (simplicialRightConeDiagram.app I)).app C ≫ (ihom I).map ev :=
      ((MonoidalClosed.pre (simplicialRightConeDiagram.app I)).naturality ev).symm
    have hres : (colimitDiagrams I C).ι ≫ (MonoidalClosed.pre (simplicialRightConeDiagram.app I)).app C =
        colimitDiagramRestriction I C := colimitDiagramRestriction_eq.symm
    rw [Category.assoc, Category.assoc, hnat, ← Category.assoc (colimitDiagrams I C).ι, hres,
      ← Category.assoc s, hs, Category.id_comp]
  have hApex1 : AreHomotopic (g ≫ evalAtVertex (coneApex I) F)
      ((ihom I).map ev ≫ colimitFunctorFromSection M.chooseCone) := by
    have h := areHomotopic_apex_transpose M.restrict_chooseCone r hr
    rw [hbase, colimitConeApex_eq_app_coneApex, ← transposeFamily_apply, transposeFamily_twice] at h
    exact h
  have hApexEq : g ≫ evalAtVertex (coneApex I) F = colimitFunctorFromSection s ≫ ev := by
    dsimp only [g]
    rw [Category.assoc, Category.assoc, ihom_map_comp_evalAtVertex,
      ← Category.assoc (colimitDiagrams I C).ι, ← Category.assoc s, ← colimitFunctor_eq_apex s]
  have hHom : AreHomotopic (colimitFunctorFromSection s ≫ ev)
      ((ihom I).map ev ≫ colimitFunctorFromSection M.chooseCone) :=
    hApexEq ▸ hApex1
  have hEvLeft : IsLeftExact ev :=
    hp.isCocartesian.isLeftExact_strictFiberSectionEvaluation p
      (fun w ↦ (hp.fiberTopos w).admitsFiniteColimits_op) v
  have hIhomEvLeft : IsLeftExact ((ihom I).map ev) := by
    refine (isLeftExact_iff_preservesFiniteLimitDiagrams
      (admitsFiniteLimits_functor I C hCFin) _).2 fun K' _ q' hq' ↦ ?_
    refine (isFiniteLimitDiagram_functor_iff hFFin _).2 fun i ↦ ?_
    rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]
    exact (isLeftExact_iff_preservesFiniteLimitDiagrams hCFin ev).1 hEvLeft K' _
      ((isFiniteLimitDiagram_functor_iff hCFin q').1 hq' i)
  have hCompLeft : IsLeftExact ((ihom I).map ev ≫ colimitFunctorFromSection M.chooseCone) :=
    hIhomEvLeft.comp M.leftExact
  rw [Category.assoc]
  exact (isLimitDiagram_iff_of_areHomotopic (hHom.symm.comp_left q)).1
    ((isLeftExact_iff_preservesFiniteLimitDiagrams
      (admitsFiniteLimits_functor I C hCFin) _).1 hCompLeft K q hq)

private theorem small_set_of_small {A : Type (u + 1)} [Small.{u} A] :
    Small.{u} (Set A) :=
  small_of_injective
    (f := fun (S : Set A) (x : Shrink.{u} A) ↦ (equivShrink.{u} A).symm x ∈ S)
    fun S T h ↦ by
      ext a
      have ha := congrFun h (equivShrink.{u} A a)
      simpa only [Equiv.symm_apply_apply] using eq_iff_iff.1 ha

/-- **HTT Proposition 6.3.3.3.** Let `A` be a `u`-small filtered partially ordered set (nonempty
and directed) and let `p : X ⟶ nerve A` be a topos fibration. Then the full subcategory
`cartesianSections p` of `sectionSpace p (𝟙 (nerve A))` spanned by the Cartesian sections of `p`
is an accessible left exact localization of `sectionSpace p (𝟙 (nerve A))`. -/
theorem exists_accessibleLeftExactLocalization_cartesianSections
    {A : Type (u + 1)} [PartialOrder A] [Small.{u} A] [Nonempty A] [IsDirected A (· ≤ ·)]
    {X : SSet.{u + 1}} {p : X ⟶ nerve A} (hp : IsToposFibration.{u, u + 1} p) :
    ∃ L : sectionSpace p (𝟙 (nerve A)) ⟶ (cartesianSections p : SSet.{u + 1}),
      IsAccessibleLeftExactLocalization (cartesianSectionsProperty p) L := by
  let C := sectionSpace p (𝟙 (nerve A))
  let : InnerFibration p := hp.isCartesian.innerFibration
  let : C.Quasicategory := quasicategory_sectionSpace_of_innerFibration p (𝟙 (nerve A))
  let I : Type (u + 1) := { B : Set A // IsCofinalSubset B }
  let : Small.{u} (Set A) := small_set_of_small
  let : Small.{u} I := small_of_injective Subtype.val_injective
  let P : I → ObjectProperty C.HomotopyCategory := fun i ↦ pointwiseRightKanObjects p i.val
  have hStepA (i : I) := exists_accessibleLeftExactLocalization_cofinalRightKan hp i.val
  have hPreplete : ∀ i : I, (P i).IsClosedUnderIsomorphisms := fun i ↦ (hStepA i).1
  let Lfam : ∀ i : I, C ⟶ (fullSubcategory C (P i) : SSet.{u + 1}) :=
    fun i ↦ (hStepA i).2.choose
  have hLfam : ∀ i : I, IsAccessibleLeftExactLocalization (P i) (Lfam i) :=
    fun i ↦ (hStepA i).2.choose_spec
  have hCFin : AdmitsFiniteColimits C.op :=
    hp.isCocartesian.admitsFiniteColimits_op_sectionSpace p fun s ↦
      (hp.fiberTopos s).admitsFiniteColimits_op
  obtain ⟨L₀, hL₀⟩ := exists_accessibleLeftExactLocalization_iInter
    (admitsSmallColimits_sectionSpace hp) hCFin
    (hasLeftExactFilteredColimits_sectionSpace hp)
    P hPreplete Lfam hLfam
  have hPropEq : (fun x ↦ ∀ i : I, P i x) = cartesianSectionsProperty p := by
    funext x
    exact propext
      ⟨fun hx ↦ (cartesianSectionsProperty_iff_forall_cofinal_pointwiseRightKan hp.isCartesian x).2
          fun B hB ↦ hx ⟨B, hB⟩,
       fun hx ⟨B, hB⟩ ↦
          (cartesianSectionsProperty_iff_forall_cofinal_pointwiseRightKan hp.isCartesian x).1 hx B hB⟩
  change ∃ L : C ⟶ (fullSubcategory C (cartesianSectionsProperty p) : SSet.{u + 1}),
    IsAccessibleLeftExactLocalization (cartesianSectionsProperty p) L
  rw [← hPropEq]
  exact ⟨L₀, hL₀⟩

/-- In particular, under the hypotheses of HTT Proposition 6.3.3.3, `cartesianSections p` is a
left exact reflective subcategory of `sectionSpace p (𝟙 (nerve A))`. -/
theorem isReflectiveSubcategory_cartesianSections_filteredTopos
    {A : Type (u + 1)} [PartialOrder A] [Small.{u} A] [Nonempty A] [IsDirected A (· ≤ ·)]
    {X : SSet.{u + 1}} {p : X ⟶ nerve A} (hp : IsToposFibration.{u, u + 1} p) :
    ∃ L : sectionSpace p (𝟙 (nerve A)) ⟶ (cartesianSections p : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L (cartesianSections p).ι ∧ IsLeftExact L := by
  obtain ⟨L, hL⟩ := exists_accessibleLeftExactLocalization_cartesianSections hp
  exact ⟨L, hL.adjunction, hL.leftExact⟩

/-- Whenever the section quasicategory `sectionSpace p (𝟙 (nerve A))` of a topos fibration over a
`u`-small filtered poset is an ∞-topos (HTT Lemma 6.3.3.2), `cartesianSections p` is an ∞-topos. -/
theorem isInfinityTopos_cartesianSections_of_isInfinityTopos_sectionSpace
    {A : Type (u + 1)} [PartialOrder A] [Small.{u} A] [Nonempty A] [IsDirected A (· ≤ ·)]
    {X : SSet.{u + 1}} {p : X ⟶ nerve A} (hp : IsToposFibration.{u, u + 1} p)
    (hSecTopos : IsInfinityTopos.{u, u + 1} (sectionSpace p (𝟙 (nerve A)))) :
    IsInfinityTopos.{u, u + 1} (cartesianSections p : SSet.{u + 1}) := by
  let C := sectionSpace p (𝟙 (nerve A))
  let : InnerFibration p := hp.isCartesian.innerFibration
  let : C.Quasicategory := quasicategory_sectionSpace_of_innerFibration p (𝟙 (nerve A))
  let I : Type (u + 1) := { B : Set A // IsCofinalSubset B }
  let : Small.{u} (Set A) := small_set_of_small
  let : Small.{u} I := small_of_injective Subtype.val_injective
  let P : I → ObjectProperty C.HomotopyCategory := fun i ↦ pointwiseRightKanObjects p i.val
  have hStepA (i : I) := exists_accessibleLeftExactLocalization_cofinalRightKan hp i.val
  have hToposInter := (isInfinityTopos_iInter_accessibleLeftExactLocalizations hSecTopos P
    (fun i ↦ (hStepA i).1) (fun i ↦ (hStepA i).2.choose) (fun i ↦ (hStepA i).2.choose_spec)).2
  have hPropEq : (fun x ↦ ∀ i : I, P i x) = cartesianSectionsProperty p := by
    funext x
    exact propext
      ⟨fun hx ↦ (cartesianSectionsProperty_iff_forall_cofinal_pointwiseRightKan hp.isCartesian x).2
          fun B hB ↦ hx ⟨B, hB⟩,
       fun hx ⟨B, hB⟩ ↦
          (cartesianSectionsProperty_iff_forall_cofinal_pointwiseRightKan hp.isCartesian x).1 hx B hB⟩
  change IsInfinityTopos.{u, u + 1} (fullSubcategory C (cartesianSectionsProperty p) : SSet.{u + 1})
  rw [← hPropEq]
  exact hToposInter

/-- Combining HTT Proposition 6.3.3.3 (`exists_accessibleLeftExactLocalization_cartesianSections`)
with `FilteredToposEvaluation.exists_geometricMorphism_cartesianSectionsEvaluation_of_localization`:
for any `α : A` in a `u`-small directed partially ordered set `A` and any topos fibration
`p : X ⟶ nerve A`, as soon as the restricted section quasicategory over `UpperSet α` is an
∞-topos (HTT Lemma 6.3.3.2), the evaluation `cartesianSectionsEvaluation p (nerveVertex α)` is
the pushforward of a geometric morphism of ∞-topoi. -/
theorem exists_geometricMorphism_cartesianSectionsEvaluation_of_sectionSpaceTopos
    {A : Type (u + 1)} [PartialOrder A] [Small.{u} A] [IsDirected A (· ≤ ·)] (α : A)
    {X : SSet.{u + 1}} {p : X ⟶ nerve A} (hp : IsToposFibration.{u, u + 1} p)
    (hSecTopos : IsInfinityTopos.{u, u + 1}
      (sectionSpace (pullback.snd p (upperSetInclusion α)) (𝟙 (nerve (UpperSet α))))) :
    ∃ g : GeometricMorphism.{u, u + 1} (cartesianSections p : SSet.{u + 1})
        (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) (nerveVertex α))),
      g.pushforward = cartesianSectionsEvaluation p (nerveVertex α) := by
  let : Small.{u} (UpperSet α) := small_of_injective Subtype.val_injective
  let : Nonempty (UpperSet α) := ⟨⟨α, le_rfl⟩⟩
  let : IsDirected (UpperSet α) (· ≤ ·) :=
    ⟨fun a b ↦ by
      obtain ⟨c, hac, hbc⟩ := IsDirected.directed (r := (· ≤ ·)) a.val b.val
      exact ⟨⟨c, a.property.trans hac⟩, hac, hbc⟩⟩
  have hp' : IsToposFibration.{u, u + 1} (pullback.snd p (upperSetInclusion α)) :=
    hp.pullback (upperSetInclusion α)
  exact exists_geometricMorphism_cartesianSectionsEvaluation_of_localization α hp
    (isInfinityTopos_cartesianSections_of_isInfinityTopos_sectionSpace hp' hSecTopos)
    (isReflectiveSubcategory_cartesianSections_filteredTopos hp')

end

end HigherToposTheory.FilteredToposCartesianSections
