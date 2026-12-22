module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
public import HigherToposTheory.Chapter5.RightFibrationPresheaves

import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter5.IndAmbientCones

/-!
# Slices of presheaf ∞-categories

For a presheaf `X` on a small quasicategory `A`, the slice `𝒫(A)_{/X}` is equivalent to the
presheaves on the ∞-category of elements of `X`, that is, on a small model of the fibre product
`A ×_{𝒫(A)} 𝒫(A)_{/X}` (`exists_presheafEquivalence_slice`). This is a version of
[HTT Corollary 5.1.6.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=351), which is also
being formalized independently elsewhere in the Book for slices over diagrams.

We also record that slices inherit small colimits, and that the projection preserves them.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits ambientLift
  densityIndex)
open HigherToposTheory.PointwiseKanExtension (relativeLink)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-- The overcategory of a diagram inherits small colimits. -/
theorem admitsSmallColimits_diagramSlice {K C : SSet.{v}} [C.Quasicategory]
    (hC : AdmitsSmallColimits.{u} C) (p : K ⟶ C) :
    AdmitsSmallColimits.{u} (simplicialOvercategory p) := by
  intro J _ d
  obtain ⟨c, hc, hcol⟩ := hC (d ≫ simplicialOvercategoryProjection p)
  obtain ⟨f, hf, hf', -⟩ := exists_isColimitDiagram_of_exists_isInfinityColimit_postcomp p d
    ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨c, hc⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 (by rwa [Equiv.apply_symm_apply])⟩
  exact ⟨f, hf, hf'⟩

/-- The projection from the overcategory of a diagram detects small colimits. -/
theorem isColimitDiagram_comp_simplicialOvercategoryProjection_iff {J K C : SSet.{v}}
    [C.Quasicategory] (hC : AdmitsSmallColimits.{u} C) (p : K ⟶ C) [FunctorToTypes.Small.{u} J]
    (f : simplicialRightCone J ⟶ simplicialOvercategory p) :
    IsColimitDiagram (f ≫ simplicialOvercategoryProjection p) ↔ IsColimitDiagram f := by
  obtain ⟨c, hc, hcol⟩ := hC (K := J)
    ((simplicialRightConeDiagram.app J ≫ f) ≫ simplicialOvercategoryProjection p)
  exact (isColimitDiagram_iff_isColimitDiagram_comp_projection p f
    ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨c, hc⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 (by rwa [Equiv.apply_symm_apply])⟩).symm

/-- The projection from the overcategory of a diagram preserves small colimits. -/
theorem preservesSmallColimits_simplicialOvercategoryProjection {K C : SSet.{v}} [C.Quasicategory]
    (hC : AdmitsSmallColimits.{u} C) (p : K ⟶ C) :
    PreservesSmallColimits.{u} (simplicialOvercategoryProjection p) :=
  fun {_} _ f hf ↦ (isColimitDiagram_comp_simplicialOvercategoryProjection_iff hC p f).2 hf

/-- A `u`-small simplicial set in the ambient universe has a model in universe `u`. -/
theorem exists_smallModel (K : SSet.{max (u + 1) w}) [FunctorToTypes.Small.{u} K] :
    ∃ S : SSet.{u}, Nonempty (ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj S) ≅ K) :=
  ⟨FunctorToTypes.shrink.{u} K,
    ⟨NatIso.ofComponents
      (fun d ↦ (Equiv.ulift.trans (Equiv.ulift.trans (equivShrink (K.obj d)).symm)).toIso) (by
        intro d e f
        ext x
        exact Equiv.symm_apply_apply (equivShrink (K.obj e)) _)⟩⟩

/-- A small quasicategory in the ambient universe is isomorphic to the lift of a quasicategory in
universe `u`. -/
theorem exists_smallModel_quasicategory (K : SSet.{max (u + 1) w}) [K.Quasicategory]
    [FunctorToTypes.Small.{u} K] : ∃ (S : SSet.{u}) (_ : S.Quasicategory),
      Nonempty (ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj S) ≅ K) := by
  obtain ⟨S, ⟨i⟩⟩ := exists_smallModel.{u, w} K
  have : (ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj S)).Quasicategory :=
    have : InnerFibration i.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
    quasicategory_of_innerFibration i.hom
  exact ⟨S, (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).1
    ((LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).1 this), ⟨i⟩⟩

/-- Presheaves on a small simplicial set have small colimits, in every ambient universe. -/
theorem admitsSmallColimits_presheaves (A : SSet.{u}) :
    AdmitsSmallColimits.{u} (PresheafAmbient.presheaves.{u, w} A) :=
  fun {_} hK d ↦ admitsColimitsIndexedBy_presheaves A hK d

/-- **Slices of presheaves.** Let `p : K ⟶ 𝒫(A)` be a diagram of presheaves on a small
quasicategory `A`, and suppose that the comma category of representable presheaves over `p` is
small. Then `𝒫(A)_{/p}` is equivalent to the presheaves on a small model `S` of this comma
category, by a functor which extends the projection to `𝒫(A)_{/p}`. -/
theorem exists_presheafEquivalence_simplicialOvercategory (A : SSet.{u}) [A.Quasicategory]
    {K : SSet.{max (u + 1) w}} (p : K ⟶ PresheafAmbient.presheaves.{u, w} A)
    [FunctorToTypes.Small.{u} (relativeLink (PresheafAmbient.yoneda.{u, w} A) p)] :
    ∃ (S : SSet.{u}) (_ : S.Quasicategory)
      (i : ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj S) ≅
        relativeLink (PresheafAmbient.yoneda.{u, w} A) p)
      (F : PresheafAmbient.presheaves.{u, w} S ⟶ simplicialOvercategory p),
      PreservesSmallColimits.{u} F ∧ categoricalEquivalences F ∧
      AreHomotopic (PresheafAmbient.yoneda.{u, w} S ≫ F) (i.hom ≫ pullback.fst _ _) := by
  have hq := isRightFibration_simplicialOvercategoryProjection p
  have := quasicategory_simplicialOvercategory p
  have := hq.innerFibration
  have := quasicategory_lifted.{u, w} A
  have : InnerFibration (pullback.snd (simplicialOvercategoryProjection p)
      (PresheafAmbient.yoneda.{u, w} A)) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff _).1 inferInstance))
  have : (relativeLink (PresheafAmbient.yoneda.{u, w} A) p).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  obtain ⟨S, hS, ⟨i⟩⟩ :=
    exists_smallModel_quasicategory.{u, w} (relativeLink (PresheafAmbient.yoneda.{u, w} A) p)
  obtain ⟨F, hF, hF', h⟩ := exists_presheafEquivalence_of_isRightFibration A S hq
    (admitsSmallColimits_diagramSlice (admitsSmallColimits_presheaves A) p)
    (preservesSmallColimits_simplicialOvercategoryProjection (admitsSmallColimits_presheaves A) p)
    i.hom (categoricalEquivalences.of_isIso i.hom)
  exact ⟨S, hS, i, F, hF, hF', h⟩

/-- **The slice of presheaves over a presheaf.** For a presheaf `X` on a small quasicategory `A`,
the slice `𝒫(A)_{/X}` is equivalent to the presheaves on a small model of the category of
elements of `X`, whose objects are the maps from a representable presheaf to `X`. -/
theorem exists_presheafEquivalence_slice (A : SSet.{u}) [A.Quasicategory]
    (X : (PresheafAmbient.presheaves.{u, w} A) _⦋0⦌) :
    ∃ (S : SSet.{u}) (_ : S.Quasicategory)
      (i : ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj S) ≅ densityIndex A X)
      (F : PresheafAmbient.presheaves.{u, w} S ⟶
        simplicialOvercategory (SSet.const X : Δ[0] ⟶ _)),
      PreservesSmallColimits.{u} F ∧ categoricalEquivalences F ∧
      AreHomotopic (PresheafAmbient.yoneda.{u, w} S ≫ F) (i.hom ≫ pullback.fst _ _) :=
  have := PresheafAmbient.densityIndex_small A X
  exists_presheafEquivalence_simplicialOvercategory A _

end

end HigherToposTheory
