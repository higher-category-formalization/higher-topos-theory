module

public import HigherToposTheory.Chapter5.PresheafPresentability
import all HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly

/-!
# Presheaves as filtered colimits of small colimits of representables

A step in the proof of
[HTT Lemma 6.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=628)
(April 9, 2017, printed p. 610).

`exists_smallYonedaColimit_presentation`: every presheaf `X` on a small simplicial set is the
apex of a colimit cone over a small `κ`-filtered simplicial set each of whose base vertices is
the apex of a colimit cone over a `κ`-small diagram of representable presheaves. The stages are
the `κ`-small subcomplexes of the Yoneda density index of `X`; this is the decomposition used on
`main` for HTT Example 5.4.2.7 (`isKappaAccessibleQuasicategory_printedPresheaves`).
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsKappaSmall)
open scoped Simplicial

universe u

namespace HigherToposTheory.ColimitCompletion

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Every presheaf `X` is the apex of a small `κ`-filtered colimit cone whose base vertices are
apices of colimit cones over `κ`-small diagrams of representable presheaves. -/
theorem exists_smallYonedaColimit_presentation (A : SSet.{u}) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (X : (printedPresheaves A) _⦋0⦌) :
    ∃ (N : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} N)
      (c : simplicialRightCone N ⟶ printedPresheaves A),
      IsKappaFiltered N κ ∧ IsColimitDiagram c ∧ colimitConeApex c = X ∧
      ∀ n : N _⦋0⦌, ∃ (K : SSet.{u + 1}) (_ : IsKappaSmall K κ)
        (g : K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj A)
        (q : simplicialRightCone K ⟶ printedPresheaves A),
        simplicialRightConeDiagram.app K ≫ q = g ≫ printedYonedaEmbedding A ∧
          IsColimitDiagram q ∧
          colimitConeApex q = (simplicialRightConeDiagram.app N ≫ c).app (op ⦋0⦌) n := by
  let P := printedPresheaves A
  have hAdmits : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} P :=
    admitsSmallColimits_printedPresheaves A
  let K := printedYonedaDensityIndex A X
  let : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall A X
  let p := printedYonedaDensityDiagram A X
  let F := DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily K κ)
  have hStageEx (I : SmallSubcomplex K κ) :
      ∃ q : simplicialRightCone (F.obj I).left ⟶ P,
        simplicialRightConeDiagram.app (F.obj I).left ≫ q = (F.obj I).hom ≫ p ∧
          IsColimitDiagram q := by
    let : FunctorToTypes.Small.{u} (F.obj I).left :=
      fun d ↦ small_of_injective Subtype.val_injective
    exact hAdmits ((F.obj I).hom ≫ p)
  choose qStage hqBase hqCol using hStageEx
  obtain ⟨r, hrPrefix, hrCone⟩ :=
    DiagramDecomposition.exists_decomposition_extension F p qStage hqBase hqCol
  have hrStageCol (I : SmallSubcomplex K κ) :
      IsColimitDiagram (DiagramDecomposition.coneMap F I ≫ r) := by
    rw [hrCone I]
    exact hqCol I
  let d : nerve (SmallSubcomplex K κ) ⟶ P := DiagramDecomposition.nerveInclusion F ≫ r
  have hApexDens :
      (simplicialUndercategoryProjection p).app (op ⦋0⦌)
        ((simplicialUndercategoryVertexEquiv p).symm
          ⟨printedYonedaDensityCone A X, printedYonedaDensityCone_diagram A X⟩) = X := by
    rw [simplicialUndercategoryProjection_app_symm]
    exact (congrArg SSet.yonedaEquiv (printedYonedaDensityCone_apex A X)).trans
      (SSet.yonedaEquiv_const X)
  have hInitDens :
      SimplicialMap.IsHInitial
        ((simplicialUndercategoryVertexEquiv p).symm
          ⟨printedYonedaDensityCone A X, printedYonedaDensityCone_diagram A X⟩) := by
    rw [← isInfinityColimit_iff_isHInitial, isInfinityColimit_iff_isColimitDiagram,
      Equiv.apply_symm_apply]
    exact isColimitDiagram_printedYonedaDensityCone A X
  obtain ⟨hnd, hdeg⟩ := smallSubcomplexFamily_simplexLiftConditions K hκ
  obtain ⟨cVert, hcApex, hcInit⟩ :=
    (DiagramDecomposition.exists_colimit_at_iff_of_simplexLiftConditions F p r hrPrefix
      hrStageCol hnd hdeg X).1 ⟨_, hApexDens, hInitDens⟩
  let cPair := simplicialUndercategoryVertexEquiv d cVert
  let c : simplicialRightCone (nerve (SmallSubcomplex K κ)) ⟶ P := cPair.1
  have hcBase : simplicialRightConeDiagram.app (nerve (SmallSubcomplex K κ)) ≫ c = d := cPair.2
  have hcCol : IsColimitDiagram c :=
    (isInfinityColimit_iff_isColimitDiagram d cVert).1
      ((isInfinityColimit_iff_isHInitial d cVert).2 hcInit)
  have hcApexEq : colimitConeApex c = X := by
    have h1 := simplicialUndercategoryProjection_app_symm d cPair
    rw [Equiv.symm_apply_apply] at h1
    exact h1.symm.trans hcApex
  refine ⟨nerve (SmallSubcomplex K κ), small_nerve_smallSubcomplex κ, c,
    SmallSubcomplex.isKappaFiltered_nerve hκ, hcCol, hcApexEq, fun k ↦ ?_⟩
  let I : SmallSubcomplex K κ := nerveEquiv k
  have hk : nerveEquiv.symm I = k := Equiv.symm_apply_apply nerveEquiv k
  let gI : (F.obj I).left ⟶ SSet.uliftFunctor.{u + 1, u}.obj A :=
    (F.obj I).hom ≫ PointwiseKanExtension.linkProjection (printedYonedaEmbedding A) (SSet.const X)
  have hBase : simplicialRightConeDiagram.app (F.obj I).left ≫
      (DiagramDecomposition.coneMap F I ≫ r) = gI ≫ printedYonedaEmbedding A := by
    rw [hrCone I, hqBase I]
    rfl
  have hApexEq : colimitConeApex (DiagramDecomposition.coneMap F I ≫ r) =
      (simplicialRightConeDiagram.app _ ≫ c).app (op ⦋0⦌) k := by
    have h2 : colimitConeApex (DiagramDecomposition.coneMap F I ≫ r) =
        r.app (op ⦋0⦌) (DiagramDecomposition.vertex F I) := by
      change r.app (op ⦋0⦌) ((DiagramDecomposition.coneMap F I).app (op ⦋0⦌)
        (simplicialRightConeVertex (F.obj I).left)) = _
      rw [DiagramDecomposition.coneMap_vertex F I]
    have h3 : (DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌) (nerveEquiv.symm I) =
        DiagramDecomposition.vertex F I := rfl
    rw [h2, hcBase, ← hk]
    exact congrArg (r.app (op ⦋0⦌)) h3.symm
  exact ⟨(F.obj I).left, I.property, gI, _, hBase, hrStageCol I, hApexEq⟩

end

end HigherToposTheory.ColimitCompletion
