module

public import HigherToposTheory.Chapter7.CompactOpenImageSheaves
public import HigherToposTheory.Chapter7.MonotoneCollage
import HigherToposTheory.Chapter7.PosetConeCofinality
import all HigherToposTheory.Chapter5.AccessibleFunctorSmallData

/-!
# The neighborhood cocones of compact-open image evaluation

The compact-open part of the preimage collage maps to the actual compact and
open subsets of the target. Its mixed relations are precisely the inclusions
of compact images in target opens. This identifies the colimit criteria on the
whole specification of the restriction maps at once.
-/

public section

open CategoryTheory Opposite SSet TopCat TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory.SpectralQuotientSheafDescent

open MonotoneCollage CompactOrOpen KSheafLocality FullInclusionKanExtension

variable {X Y : TopCat.{u}} (p : X ⟶ Y)

/-- The preimage collage retaining every target-space open and just the
compact opens of the source space. -/
abbrev compactOpenImageCollage :=
  {a : MonotoneCollage (preimageOpens p.hom) //
    match a with
    | .source _ => True
    | .target U => IsCompact (U : Set X)}

/-- An original open of the target in the restricted collage. -/
@[expose] def compactOpenImageCollageOpen (V : Opens Y) : compactOpenImageCollage p :=
  ⟨.source V, trivial⟩

/-- A compact open of the source in the restricted collage. -/
@[expose] def compactOpenImageCollageCompact (U : CompactOpen X) : compactOpenImageCollage p :=
  ⟨.target U.1, U.2⟩

/-- The map carrying source-side compact opens to their literal compact images
and retaining the original opens of the target. -/
@[expose] def compactOpenImageCollageMap : compactOpenImageCollage p →o CompactOrOpen Y where
  toFun a := match a with
    | ⟨.source V, _⟩ => fromOpen V
    | ⟨.target U, hU⟩ => fromCompact (imageCompactOpens p ⟨U, hU⟩)
  monotone' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    cases a <;> cases b
    · exact h
    · exact False.elim (not_source_le_target h)
    · exact Set.image_subset_iff.2 (target_le_source.1 h)
    · exact Set.image_mono h

/-- The mixed relation is exactly containment in the open's original preimage. -/
theorem compactOpenImageCollageMap_le_open (a : compactOpenImageCollage p) (V : Opens Y) :
    a ≤ compactOpenImageCollageOpen p V ↔ compactOpenImageCollageMap p a ≤ fromOpen V := by
  rcases a with ⟨a, ha⟩
  cases a with
  | source W => rfl
  | target U => exact Set.image_subset_iff.symm

/-- The predicate selecting opens from the target within the collage. -/
@[expose] def IsCompactImageCollageOpen (a : compactOpenImageCollage p) : Prop :=
  ∃ V, compactOpenImageCollageOpen p V = a

/-- Pulling a target diagram back to the compact-open collage preserves its
pointwise open-neighborhood colimit cones, with the same restriction maps. -/
theorem isColimitDiagram_compactOpenImageCollage_iff {C : SSet.{u}} [C.Quasicategory]
    (H : nerve (CompactOrOpen Y)ᵒᵖ ⟶ C) (a : compactOpenImageCollage p) :
    IsColimitDiagram (posetCocone (IsCompactImageCollageOpen p) a ≫
      nerveMap (compactOpenImageCollageMap p).monotone.functor.op ≫ H) ↔
    IsColimitDiagram (posetCocone (fun W : CompactOrOpen Y ↦ IsOpen W.1)
      (compactOpenImageCollageMap p a) ≫ H) := by
  let f := compactOpenImageCollageMap p
  refine isColimitDiagram_posetCocone_comp_iff f H (fun b _ hb ↦ ?_) fun b hb hOpen ↦ ?_
  · obtain ⟨V, rfl⟩ := hb
    exact V.isOpen
  · let V : Opens Y := ⟨b.1, hOpen⟩
    let b' := compactOpenImageCollageOpen p V
    have he : f b' = b := Subtype.ext rfl
    have hab' : a ≤ b' := (compactOpenImageCollageMap_le_open p a V).2
      (show f a ≤ f b' from he.symm ▸ hb)
    refine ⟨⟨b', hab', ⟨V, rfl⟩, he.le⟩, .inl ?_⟩
    rintro x ⟨_, ⟨W, rfl⟩, hx⟩ y ⟨_, ⟨Z, rfl⟩, hy⟩
    exact ⟨b', ⟨hab', ⟨V, rfl⟩, he.le⟩,
      (compactOpenImageCollageMap_le_open p _ V).2 (he.symm ▸ hx),
      (compactOpenImageCollageMap_le_open p _ V).2 (he.symm ▸ hy)⟩

/-- The target's compact-or-open extension, evaluated on the literal collage,
is pointwise left Kan extended from the opens of the target. -/
theorem isPointwiseLeftKan_comp_compactOpenImageCollageMap {C : SSet.{u}} [C.Quasicategory]
    {H : nerve (CompactOrOpen Y)ᵒᵖ ⟶ C}
    (hH : IsPointwiseLeftKan (posetObjProp (fun W : CompactOrOpen Y ↦ IsOpen W.1)) H) :
    IsPointwiseLeftKan (posetObjProp (IsCompactImageCollageOpen p))
      (nerveMap (compactOpenImageCollageMap p).monotone.functor.op ≫ H) := by
  rw [isPointwiseLeftKan_posetObjProp_iff]
  intro a _
  exact (isColimitDiagram_compactOpenImageCollage_iff p H a).2
    ((isColimitDiagram_inducedCommaCone_iff_posetCocone
      (fun W : CompactOrOpen Y ↦ IsOpen W.1) H (compactOpenImageCollageMap p a)).1 (hH _))

/-- The compact-open collage includes into the full preimage collage. -/
@[expose] def compactOpenImageCollageInclusion :
    compactOpenImageCollage p →o MonotoneCollage (preimageOpens p.hom) :=
  ⟨Subtype.val, fun _ _ h ↦ h⟩

private theorem compactOpenImageCollage_isSource_iff (a : compactOpenImageCollage p) :
    IsCompactImageCollageOpen p a ↔ IsSource (preimageOpens p.hom) a.val := by
  constructor
  · rintro ⟨V, rfl⟩
    exact ⟨V, rfl⟩
  · rintro ⟨V, hV⟩
    exact ⟨V, Subtype.ext hV⟩

/-- Restricting the full preimage left Kan extension to the compact-open
collage retains the pointwise extension from the target opens. -/
theorem isPointwiseLeftKan_comp_compactOpenImageCollageInclusion {C : SSet.{u}} [C.Quasicategory]
    {E : nerve (MonotoneCollage (preimageOpens p.hom))ᵒᵖ ⟶ C}
    (hE : IsPointwiseLeftKan (posetObjProp (IsSource (preimageOpens p.hom))) E) :
    IsPointwiseLeftKan (posetObjProp (IsCompactImageCollageOpen p))
      (nerveMap (compactOpenImageCollageInclusion p).monotone.functor.op ≫ E) := by
  refine (isPointwiseLeftKan_posetObjProp_iff _ _).2 fun a _ ↦ ?_
  exact (isColimitDiagram_posetCocone_comp_iff_of_embedding (compactOpenImageCollageInclusion p)
    (fun h ↦ h) E (fun b _ ↦ compactOpenImageCollage_isSource_iff p b)
    (fun b _ ⟨V, hV⟩ ↦ ⟨compactOpenImageCollageOpen p V, hV⟩)).2
      ((isColimitDiagram_inducedCommaCone_iff_posetCocone
        (IsSource (preimageOpens p.hom)) E a.val).1 (hE _))

/-- The full preimage left Kan extension and the target compact-or-open
extension agree on the compact-open collage when their restrictions to the
target opens agree. This compares the mixed restriction maps as well as the
compact-open values. -/
theorem areHomotopic_compactOpenImageCollage_of_restrict_eq {C : SSet.{u}} [C.Quasicategory]
    {E : nerve (MonotoneCollage (preimageOpens p.hom))ᵒᵖ ⟶ C}
    {H : nerve (CompactOrOpen Y)ᵒᵖ ⟶ C}
    (hE : IsPointwiseLeftKan (posetObjProp (IsSource (preimageOpens p.hom))) E)
    (hH : IsPointwiseLeftKan (posetObjProp (fun W : CompactOrOpen Y ↦ IsOpen W.1)) H)
    (h : let ι := (fullSubcategory (nerve (compactOpenImageCollage p)ᵒᵖ)
              (posetObjProp (IsCompactImageCollageOpen p))).ι
         ι ≫ (nerveMap (compactOpenImageCollageInclusion p).monotone.functor.op ≫ E) =
           ι ≫ (nerveMap (compactOpenImageCollageMap p).monotone.functor.op ≫ H)) :
    AreHomotopic (nerveMap (compactOpenImageCollageInclusion p).monotone.functor.op ≫ E)
      (nerveMap (compactOpenImageCollageMap p).monotone.functor.op ≫ H) :=
  AccessibleFunctorSmallData.areHomotopic_of_isPointwiseLeftKan_of_areHomotopic_restrict _
    (isPointwiseLeftKan_comp_compactOpenImageCollageInclusion p hE)
    (isPointwiseLeftKan_comp_compactOpenImageCollageMap p hH) (h ▸ AreHomotopic.refl _)

end HigherToposTheory.SpectralQuotientSheafDescent
