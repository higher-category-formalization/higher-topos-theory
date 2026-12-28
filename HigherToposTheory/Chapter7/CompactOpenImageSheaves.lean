module

public import HigherToposTheory.Chapter7.KSheafRestriction
public import HigherToposTheory.Chapter7.RationalChartSheafRestriction
import all HigherToposTheory.Chapter7.KSheafLocality

/-!
# Compact-open sections from the rank-one image

A chosen generic point of each fiber belongs to every open meeting the fiber.
Consequently, the literal image map from compact opens to compact subsets
preserves the finite unions and intersections used by the compact-open sheaf
condition. A (K)-sheaf on the target therefore gives a compact-open sheaf on
the source by evaluation on these images.
-/

public section

open CategoryTheory Opposite SSet TopCat TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory.SpectralQuotientSheafDescent

open KSheafLocality

variable {X Y : TopCat.{u}} (p : X ⟶ Y)

/-- The actual compact image of each compact open of the source. -/
@[expose] def imageCompactOpens : CompactOpen X →o CompactSubsets Y :=
  (imageCompacts p.hom).comp
    ⟨fun U ↦ ⟨(U.1 : Set X), U.2⟩, fun _ _ h ↦ h⟩

/-- The original image of the intersection is the intersection of images when
each point fiber has a chosen generic point. -/
theorem imageCompactOpens_inf [QuasiSeparatedSpace X] [T2Space Y]
    (η : Y → X) (hg : ∀ x, η (p x) ⤳ x) (hη : ∀ y, p (η y) = y)
    (U V : CompactOpen X) :
    imageCompactOpens p (U ⊓ V) =
      interCompact (imageCompactOpens p U) (imageCompactOpens p V) := by
  apply Subtype.ext
  change p '' ((U.1 : Set X) ∩ (V.1 : Set X)) = p '' (U.1 : Set X) ∩ p '' (V.1 : Set X)
  refine Set.Subset.antisymm (Set.image_inter_subset _ _ _) ?_
  rintro y ⟨⟨x, hx, hxy⟩, z, hz, hzy⟩
  refine ⟨η y, ⟨?_, ?_⟩, hη y⟩
  · exact hxy ▸ (hg x).mem_open U.1.isOpen hx
  · exact hzy ▸ (hg z).mem_open V.1.isOpen hz

/-- Evaluate a compact-subset diagram at the literal compact images. -/
abbrev compactOpenImagePresheaf {C : SSet.{u}} (F : (nerve (CompactSubsets Y)).op ⟶ C) :
    nerve (CompactOpen X)ᵒᵖ ⟶ C :=
  nerveMap (imageCompactOpens p).monotone.functor.op ≫ (nerveOpIso _).hom ≫ F

/-- A target (K)-sheaf satisfies the compact-open sheaf condition on these
image evaluations and their original restrictions. -/
theorem isCompactOpenSheaf_comp_imageCompactOpens [QuasiSeparatedSpace X] [T2Space Y]
    (η : Y → X) (hg : ∀ x, η (p x) ⤳ x) (hη : ∀ y, p (η y) = y)
    {C : SSet.{u}} [C.Quasicategory]
    {F : (nerve (CompactSubsets Y)).op ⟶ C} (hF : IsKSheaf F) :
    IsCompactOpenSheaf (compactOpenImagePresheaf p F) := by
  rw [isKSheaf_iff_posetCocone] at hF
  refine ⟨?_, fun U V ↦ ?_⟩
  · have h : imageCompactOpens p (⊥ : CompactOpen X) = emptyCompact :=
      Subtype.ext (Set.image_empty _)
    have he : (nerveMap (imageCompactOpens p).monotone.functor.op ≫ (nerveOpIso _).hom).app
        (op ⦋0⦌) (posetOpVertex (⊥ : CompactOpen X)) = compactVertex emptyCompact := by
      rw [compactVertex, ← nerveOpIso_hom_nerveVertex]
      exact congrArg ((nerveOpIso (CompactSubsets Y)).hom.app (op ⦋0⦌))
        (ComposableArrows.ext₀ (congrArg op h))
    change IsFinal C (F.app (op ⦋0⦌) ((nerveMap (imageCompactOpens p).monotone.functor.op ≫
      (nerveOpIso _).hom).app (op ⦋0⦌) (posetOpVertex (⊥ : CompactOpen X))))
    rw [he]
    exact hF.1
  · unfold compactOpenImagePresheaf
    rw [← Category.assoc, posetSquare_comp_nerveMap]
    have hsup : imageCompactOpens p (U ⊔ V) =
        unionCompact (imageCompactOpens p U) (imageCompactOpens p V) :=
      Subtype.ext (Set.image_union _ _ _)
    have hinf := imageCompactOpens_inf p η hg hη U V
    have h := hF.2.1 (imageCompactOpens p U) (imageCompactOpens p V)
    revert h
    generalize_proofs a b c d a' b' c' d'
    revert a b c d a' b' c' d'
    rw [hsup, hinf]
    exact fun _ _ _ _ _ _ _ _ h ↦ h

/-- The compact-open sheaf condition on the actual smaller chart uses the
restriction of the same chosen generizations to the literal image. -/
theorem isCompactOpenSheaf_comp_openChartMap (U : Opens X)
    [QuasiSeparatedSpace ↑((Opens.toTopCat X).obj U)] [T2Space Y]
    (η : Y → X) (hg : ∀ x, η (p x) ⤳ x) (hη : ∀ y, p (η y) = y)
    {C : SSet.{u}} [C.Quasicategory]
    {F : (nerve (CompactSubsets (p '' (U : Set X)))).op ⟶ C} (hF : IsKSheaf F) :
    IsCompactOpenSheaf (compactOpenImagePresheaf (openChartMap p U) F) :=
  isCompactOpenSheaf_comp_imageCompactOpens (openChartMap p U) (openChartGeneric p U η hg)
    (openChartGeneric_specializes p U η hg) (openChartMap_generic p U η hg hη) hF

end HigherToposTheory.SpectralQuotientSheafDescent
