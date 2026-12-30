module

public import HigherToposTheory.Chapter5.IndIdempotentCompletion
public import HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter5.IndKanExtension
import all HigherToposTheory.Chapter5.CompactYonedaInInd
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import HigherToposTheory.Chapter5.IndAmbientCones
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# Accessibility of small idempotent-complete ∞-categories (HTT Corollary 5.4.3.6)

[HTT Corollary 5.4.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=449)
(April 9, 2017, printed p. 431). For a small quasicategory `C : SSet.{u}`,
accessibility coincides with idempotent completeness
(`isAccessibleQuasicategory_iff_isIdempotentComplete` and
`isAccessibleQuasicategory_ulift_iff_isIdempotentComplete`). Moreover, when `C` is
small and idempotent complete and `D` is any accessible quasicategory (indeed any
quasicategory having small `κ`-filtered colimits for some regular cardinal `κ`), every
functor `f : L(C) ⟶ D` (and every `f : C ⟶ D` when `D : SSet.{u}`) is accessible, i.e.,
`τ`-continuous for some regular cardinal `τ`
(`exists_isSmallKappaContinuous_of_small_idempotentComplete` and
`exists_isKappaContinuous_of_small_idempotentComplete`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

private theorem hasSmallKappaFilteredColimits_of_le {C : SSet.{u}} {κ τ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) (hτ : τ.IsRegular) (hκτ : κ ≤ τ) :
    HasSmallKappaFilteredColimits.{u, v, w} C τ where
  quasicategory := hC.quasicategory
  isRegular := hτ
  exists_colimit hK p := hC.exists_colimit (hK.of_le hC.isRegular hκτ) p

/-- For any small quasicategory `C : SSet.{u}` and regular cardinal `κ : Cardinal.{v}`,
`Ind_κ(C)` is `κ`-accessible (`IsKappaAccessibleQuasicategory`). -/
theorem isKappaAccessibleQuasicategory_indObjects (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaAccessibleQuasicategory.{u + 1, v, u} (indObjects C κ : SSet.{u + 1}) κ := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (indObjects C κ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  refine ⟨hasSmallKappaFilteredColimits_indObjects C hκ,
    L.obj C, inferInstance, fun _ ↦ Small.mk' Equiv.ulift,
    indYonedaEmbedding C κ hκ, indYonedaEmbedding_isFullyFaithful C κ hκ, ?_, ?_⟩
  · intro b
    exact isKappaCompactObject_printedIndYonedaVertex hκ b.down
  · intro X
    let K := printedYonedaDensityIndex C X.val
    let : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall C X.val
    have hK : IsKappaFiltered K κ :=
      (isKappaFiltered_printedYonedaDensityIndex_iff_indKanExtension X.val).2
        ((mem_indObjects_obj_zero C κ X.val).1 X.property)
    refine ⟨K, inferInstance, hK,
      PointwiseKanExtension.linkProjection (printedYonedaEmbedding C) (SSet.const X.val),
      indYonedaDensityCone C κ hκ X, ?_,
      isColimitDiagram_indYonedaDensityCone C κ hκ X, ?_⟩
    · apply (cancel_mono (indObjects C κ).ι).1
      rw [Category.assoc, indYonedaDensityCone_ι, Category.assoc, indYonedaEmbedding_ι]
      exact printedYonedaDensityCone_diagram C X.val
    · have hPt : simplicialRightConePoint.app K ≫ indYonedaDensityCone C κ hκ X = SSet.const X := by
        apply (cancel_mono (indObjects C κ).ι).1
        rw [Category.assoc, indYonedaDensityCone_ι, printedYonedaDensityCone_apex, SSet.const_comp]
        rfl
      have hVert : (indYonedaDensityCone C κ hκ X).app (op ⦋0⦌) (simplicialRightConeVertex K) = X := by
        have h := congrArg SSet.yonedaEquiv hPt
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
        exact h
      exact ⟨eqToIso (congrArg HomotopyCategory.mk hVert)⟩

/-- For any small quasicategory `C : SSet.{u}` and regular cardinal `κ : Cardinal.{u}`,
`Ind_κ(C)` is an accessible quasicategory (`IsAccessibleQuasicategory`). -/
theorem isAccessibleQuasicategory_indObjects (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsAccessibleQuasicategory.{u, u + 1} (indObjects C κ : SSet.{u + 1}) := by
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (indObjects C κ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  refine ⟨?_, κ, isKappaAccessibleQuasicategory_indObjects C hκ⟩
  intro x y
  let : (HigherToposTheory.rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  let : (HigherToposTheory.rightMappingSpace ((indObjects C κ).ι.app (op ⦋0⦌) x)
      ((indObjects C κ).ι.app (op ⦋0⦌) y)).KanComplex := rightMappingSpace_kanComplex _ _
  have hFF := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
    (indObjects C κ).ι).1 (isFullyFaithful_fullSubcategory_ι (C := printedPresheaves C)
      (fun F ↦ IsIndObject C κ (HomotopyCategory.objEquiv F))) x y
  obtain ⟨g, hgf, hfg⟩ := hFF
  exact isEssentiallySmallSpace_of_homotopyInverse g
    ⟨HigherToposTheory.rightMappingSpaceMap (indObjects C κ).ι x y, hfg, hgf⟩
    (locallySmall_printedPresheaves C ((indObjects C κ).ι.app (op ⦋0⦌) x)
      ((indObjects C κ).ι.app (op ⦋0⦌) y))

/-- **HTT Corollary 5.4.3.6 (part 1, native universe).** For a small quasicategory
`C : SSet.{u}`, accessibility is equivalent to idempotent completeness. -/
theorem isAccessibleQuasicategory_iff_isIdempotentComplete (C : SSet.{u}) [C.Quasicategory] :
    IsAccessibleQuasicategory.{u, u} C ↔ IsIdempotentComplete C := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  constructor
  · rintro ⟨_, κ, hκ⟩
    exact hκ.1.isIdempotentComplete
  · intro hIdem
    obtain ⟨τ, hτ, _, _, hEq⟩ :=
      exists_regular_categoricalEquivalences_indYonedaEmbedding C 0 hIdem
    let : (indObjects C τ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    obtain ⟨g, hgj, hjg⟩ := (SSet.categoricalEquivalences_iff_exists_inverse _).1 hEq
    have hgEq : SSet.categoricalEquivalences g :=
      (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨indYonedaEmbedding C τ hτ, hjg, hgj⟩
    have hAccL : IsAccessibleQuasicategory.{u, u + 1} (L.obj C) :=
      (isAccessibleQuasicategory_indObjects C hτ).of_categoricalEquivalences hgEq
    exact (IsAccessibleQuasicategory.ulift_iff.{u, u} C).1 hAccL

/-- **HTT Corollary 5.4.3.6 (part 1, lifted universe).** For the universe-lifted small
quasicategory `L(C)`, accessibility is equivalent to idempotent completeness of `C`. -/
theorem isAccessibleQuasicategory_ulift_iff_isIdempotentComplete (C : SSet.{u}) [C.Quasicategory] :
    IsAccessibleQuasicategory.{u, u + 1} ((SSet.uliftFunctor.{u + 1, u}).obj C) ↔
      IsIdempotentComplete C :=
  (IsAccessibleQuasicategory.ulift_iff.{u, u} C).trans
    (isAccessibleQuasicategory_iff_isIdempotentComplete C)

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Corollary 5.4.3.6 (part 2, colimit-existence form).** If `C : SSet.{u}` is small
and idempotent complete and `D : SSet.{u + 1}` has small `κ`-filtered colimits for some
regular cardinal `κ : Cardinal.{u}`, then every functor `f : L(C) ⟶ D` is `τ`-continuous
for some regular cardinal `τ ≥ κ`. -/
theorem exists_isSmallKappaContinuous_of_hasSmallKappaFilteredColimits
    {C : SSet.{u}} [C.Quasicategory] {D : SSet.{u + 1}}
    {κ : Cardinal.{u}} (hIdem : IsIdempotentComplete C)
    (hD : HasSmallKappaFilteredColimits.{u + 1, u, u} D κ)
    (f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ D) :
    ∃ τ : Cardinal.{u}, κ ≤ τ ∧ IsSmallKappaContinuous.{u + 1, u, u} f τ := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : D.Quasicategory := hD.quasicategory
  obtain ⟨τ, hτ, hκτ, _, hEq⟩ :=
    exists_regular_categoricalEquivalences_indYonedaEmbedding C κ hIdem
  let : (indObjects C τ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (indYonedaEssentialImage C τ hτ : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hDτ : HasSmallKappaFilteredColimits.{u + 1, u, u} D τ :=
    hasSmallKappaFilteredColimits_of_le hD hτ hκτ
  let e := toIndYonedaEssentialImage C τ hτ
  have heEq : SSet.categoricalEquivalences e := categoricalEquivalences_toIndYonedaEssentialImage C τ hτ
  obtain ⟨eInv, heInvL, _⟩ := (SSet.categoricalEquivalences_iff_exists_inverse e).1 heEq
  obtain ⟨F, hFext, hFkan⟩ :=
    exists_isPointwiseLeftKan_indYonedaEssentialImage C hτ hDτ (eInv ≫ f)
  have hFcont : IsSmallKappaContinuous.{u + 1, u, u} F τ :=
    (isPointwiseLeftKan_indYonedaEssentialImage_iff_isSmallKappaContinuous C hτ F).1 hFkan
  have hHom : AreHomotopic (indYonedaEmbedding C τ hτ ≫ F) f := by
    have hEqComp : indYonedaEmbedding C τ hτ ≫ F = (e ≫ eInv) ≫ f := by
      rw [← toIndYonedaEssentialImage_ι C τ hτ, Category.assoc, hFext, Category.assoc]
    rw [hEqComp]
    simpa only [Category.id_comp] using
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 heInvL).comp_right f
  obtain ⟨g, hgj, hjg⟩ := (SSet.categoricalEquivalences_iff_exists_inverse _).1 hEq
  have hgEq : SSet.categoricalEquivalences g :=
    (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨indYonedaEmbedding C τ hτ, hjg, hgj⟩
  have hDom : HasSmallKappaFilteredColimits.{u + 1, u, u} (L.obj C) τ :=
    hasSmallKappaFilteredColimits_of_categoricalEquivalences hgEq
      (hasSmallKappaFilteredColimits_indObjects C hτ)
  refine ⟨τ, hκτ, hDom, inferInstance, fun hK c hc ↦ ?_⟩
  have hcj : IsColimitDiagram (c ≫ indYonedaEmbedding C τ hτ) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences hEq c).2 hc
  have hcjF : IsColimitDiagram ((c ≫ indYonedaEmbedding C τ hτ) ≫ F) :=
    hFcont.preserves_colimit hK (c ≫ indYonedaEmbedding C τ hτ) hcj
  rw [Category.assoc] at hcjF
  exact (isColimitDiagram_iff_of_areHomotopic_local (hHom.comp_left c)).1 hcjF

/-- **HTT Corollary 5.4.3.6 (part 2, accessible target in `SSet.{u + 1}`).** If `C : SSet.{u}`
is small and idempotent complete and `D : SSet.{u + 1}` is accessible, then every functor
`f : L(C) ⟶ D` is accessible (`∃ τ, IsSmallKappaContinuous f τ`). -/
theorem exists_isSmallKappaContinuous_of_small_idempotentComplete
    {C : SSet.{u}} [C.Quasicategory] {D : SSet.{u + 1}}
    (hIdem : IsIdempotentComplete C) (hD : IsAccessibleQuasicategory.{u, u + 1} D)
    (f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ D) :
    ∃ τ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} f τ := by
  obtain ⟨_, κ, hκ⟩ := hD
  obtain ⟨τ, _, hCont⟩ := exists_isSmallKappaContinuous_of_hasSmallKappaFilteredColimits hIdem hκ.1 f
  exact ⟨τ, hCont⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Corollary 5.4.3.6 (part 2, same-universe form).** If `C : SSet.{u}` is small and
idempotent complete and `D : SSet.{u}` is accessible, any map `f : C ⟶ D` is
accessible (`∃ τ, IsKappaContinuous f τ`). -/
theorem exists_isKappaContinuous_of_small_idempotentComplete
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hIdem : IsIdempotentComplete C) (hD : IsAccessibleQuasicategory.{u, u} D)
    (f : C ⟶ D) :
    ∃ τ : Cardinal.{u}, IsKappaContinuous f τ := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (L.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  have hDL : IsAccessibleQuasicategory.{u, u + 1} (L.obj D) :=
    (IsAccessibleQuasicategory.ulift_iff.{u, u} D).2 hD
  obtain ⟨τ, hCont⟩ := exists_isSmallKappaContinuous_of_small_idempotentComplete hIdem hDL (L.map f)
  have hDomSmall : HasSmallKappaFilteredColimits.{u, u, u} C τ :=
    (hasSmallKappaFilteredColimits_ulift_iff_local.{u, u, u} C τ).1 hCont.domain
  refine ⟨τ, ⟨inferInstance, hDomSmall.isRegular, fun {K} hK p ↦
      hDomSmall.exists_colimit (K := K) hK p⟩, inferInstance, fun {K} hK c hc ↦ ?_⟩
  let : FunctorToTypes.Small.{u} (L.obj K) := IndAmbient.small_lift.{u, u + 1, u} K
  have hKL : IsKappaFiltered (L.obj K) τ :=
    (isKappaFiltered_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff K τ).2
        ((isKappaFiltered_iff_shared _ _).1 hK))
  have hcL : IsColimitDiagram (IndAmbient.liftCone.{u, u + 1} c) :=
    (IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} c).2 hc
  have hcfL : IsColimitDiagram (IndAmbient.liftCone.{u, u + 1} c ≫ L.map f) :=
    hCont.preserves_colimit hKL _ hcL
  rw [← IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1}]
  have hEq : IndAmbient.liftCone.{u, u + 1} (c ≫ f) = IndAmbient.liftCone.{u, u + 1} c ≫ L.map f := by
    simp [IndAmbient.liftCone, Category.assoc]
    rfl
  rwa [hEq]

end

end HigherToposTheory
