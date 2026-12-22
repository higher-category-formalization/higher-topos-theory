module

import HigherToposTheory.Chapter5.IndKanExtension
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter2.RightMappingComparison
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-!
# Moving example for HTT Lemma 5.3.5.8

On the walking arrow `C = Δ[1]` with `κ = ℵ₀`, the Yoneda embedding
`j : Δ[1] ⟶ Ind(Δ[1])` separates the two endpoints `j(0) ≠ j(1)` and furnishes
a non-constant small `ℵ₀`-filtered diagram in `Ind(Δ[1])`. We apply both parts
of HTT Lemma 5.3.5.8 to the non-constant inclusion `f₀ : C⁰ ⟶ P(Δ[1])`:

1. `f₀` admits a non-constant pointwise (and §4.3.3) left Kan extension
   `f : Ind(Δ[1]) ⟶ P(Δ[1])` (`exists_isPointwiseLeftKan_indYonedaEssentialImage`),
   which is `ℵ₀`-continuous and therefore preserves the colimit cone of the
   non-constant moving diagram `j : Δ[1] ⟶ Ind(Δ[1])`.
2. Conversely, the canonical inclusion `Ind(Δ[1]) ⟶ P(Δ[1])` is `ℵ₀`-continuous
   and therefore is a left Kan extension of its restriction `f₀` to `C⁰` in both
   the pointwise and §4.3.3 senses.
-/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

private abbrev C := (Δ[1] : SSet.{0})
private abbrev I := (Δ[1] : SSet.{1})
private abbrev L := SSet.uliftFunctor.{1, 0}
private abbrev κ := Cardinal.aleph0.{1}
private lemma hκ : κ.IsRegular := Cardinal.isRegular_aleph0

private instance : C.Quasicategory :=
  (isKappaFiltered_stdSimplexOne.{0, 0} Cardinal.isRegular_aleph0).quasicategory

private instance : (L.obj C).Quasicategory :=
  (quasicategory_ulift_iff C).2 inferInstance

private abbrev pt (i : Fin 2) : (L.obj C) _⦋0⦌ :=
  ULift.up (stdSimplex.obj₀Equiv.symm i)

private abbrev j : L.obj C ⟶ (indObjects C κ : SSet.{1}) :=
  indYonedaEmbedding C κ hκ

private abbrev jEss : L.obj C ⟶ (indYonedaEssentialImage C κ hκ : SSet.{1}) :=
  toIndYonedaEssentialImage C κ hκ

private abbrev f₀ : (indYonedaEssentialImage C κ hκ : SSet.{1}) ⟶ printedPresheaves C :=
  (indYonedaEssentialImage C κ hκ).ι ≫ (indObjects C κ).ι

private theorem hasSmallKappaFilteredColimits_printedPresheaves_C :
    HasSmallKappaFilteredColimits.{1, 1, 0} (printedPresheaves C) κ where
  quasicategory := inferInstance
  isRegular := hκ
  exists_colimit {K} _ _ p := by
    obtain ⟨c, hc, hColim⟩ := exists_colimitDiagram_functorSpaces p
    exact ⟨c, hc, hColim⟩

private theorem no_backward_rightMapping_in_walkingArrow :
    IsEmpty ((rightMappingSpace (pt 1) (pt 0)) _⦋0⦌) := by
  refine ⟨fun s ↦ ?_⟩
  let a : (Δ[0] : SSet.{1}) ⟶ rightMappingSpace (pt 1) (pt 0) := SSet.yonedaEquiv.symm s
  let e := rightMappingSpaceHomEquiv (Δ[0] : SSet.{1}) (pt 1) (pt 0) a
  let φ : I ⟶ I := (simplicialJoinStdIso.{1} 0 0).inv ≫ e.val ≫ (uliftStdIso.{0, 1} ⦋1⦌).hom
  let h : ⦋1⦌ ⟶ ⦋1⦌ := stdSimplex.objEquiv (SSet.yonedaEquiv φ)
  have hφ : φ = SSet.stdSimplex.map h := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    change h = 𝟙 ⦋1⦌ ≫ h
    exact (Category.id_comp h).symm
  have h0 : h.toOrderHom 0 = 1 := by
    have hcomp : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) ≫ φ =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      have hinl : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) ≫
          (simplicialJoinStdIso.{1} 0 0).inv = simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] := by
        rw [← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [show φ = (simplicialJoinStdIso.{1} 0 0).inv ≫ e.val ≫ (uliftStdIso.{0, 1} ⦋1⦌).hom from rfl,
        ← Category.assoc, hinl, ← Category.assoc, e.property.1]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
      apply stdSimplex.obj₀Equiv.injective
      rfl
    rw [hφ, ← Functor.map_comp] at hcomp
    have hval := congrArg (fun u ↦ stdSimplex.objEquiv (SSet.yonedaEquiv u)) hcomp
    change 𝟙 ⦋0⦌ ≫ AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ ≫ h = _ at hval
    rw [Category.id_comp, SSet.yonedaEquiv_const] at hval
    exact congrArg (fun u ↦ u.toOrderHom 0) hval
  have h1 : h.toOrderHom 1 = 0 := by
    have hcomp : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫ φ =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      have hinr : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫
          (simplicialJoinStdIso.{1} 0 0).inv = simplicialJoinInr (Δ[0] : SSet.{1}) Δ[0] := by
        rw [← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [show φ = (simplicialJoinStdIso.{1} 0 0).inv ≫ e.val ≫ (uliftStdIso.{0, 1} ⦋1⦌).hom from rfl,
        ← Category.assoc, hinr, ← Category.assoc, e.property.2]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
      apply stdSimplex.obj₀Equiv.injective
      rfl
    rw [hφ, ← Functor.map_comp] at hcomp
    have hval := congrArg (fun u ↦ stdSimplex.objEquiv (SSet.yonedaEquiv u)) hcomp
    change 𝟙 ⦋0⦌ ≫ AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ ≫ h = _ at hval
    rw [Category.id_comp, SSet.yonedaEquiv_const] at hval
    exact congrArg (fun u ↦ u.toOrderHom 0) hval
  have hle : (1 : Fin 2) ≤ 0 := calc
    (1 : Fin 2) = h.toOrderHom 0 := h0.symm
    _ ≤ h.toOrderHom 1 := h.toOrderHom.monotone (Fin.zero_le 1)
    _ = 0 := h1
  exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hle

private theorem indYoneda_endpoints_ne :
    j.app (op ⦋0⦌) (pt 0) ≠ j.app (op ⦋0⦌) (pt 1) := by
  intro hEq
  obtain ⟨g, _, _⟩ :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap j).1
      (indYonedaEmbedding_isFullyFaithful C κ hκ) (pt 1) (pt 0)
  let idEdge : (Δ[0] : SSet.{1}) ⟶ rightMappingSpace (j.app (op ⦋0⦌) (pt 0)) (j.app (op ⦋0⦌) (pt 0)) :=
    (rightMappingSpaceHomEquiv (Δ[0] : SSet.{1}) _ _).symm
      ⟨SSet.const (j.app (op ⦋0⦌) (pt 0)), by simp [SSet.comp_const], by simp [SSet.comp_const]⟩
  have hNonempty : Nonempty ((rightMappingSpace (j.app (op ⦋0⦌) (pt 1)) (j.app (op ⦋0⦌) (pt 0))) _⦋0⦌) := by
    rw [← hEq]
    exact ⟨SSet.yonedaEquiv idEdge⟩
  obtain ⟨s⟩ := hNonempty
  exact no_backward_rightMapping_in_walkingArrow.false (g.app (op ⦋0⦌) s)

private theorem f₀_endpoints_ne :
    f₀.app (op ⦋0⦌) (jEss.app (op ⦋0⦌) (pt 0)) ≠
    f₀.app (op ⦋0⦌) (jEss.app (op ⦋0⦌) (pt 1)) := by
  intro hEq
  apply indYoneda_endpoints_ne
  apply Subtype.ext
  have hApp (i : Fin 2) :
      f₀.app (op ⦋0⦌) (jEss.app (op ⦋0⦌) (pt i)) =
        (indObjects C κ).ι.app (op ⦋0⦌) (j.app (op ⦋0⦌) (pt i)) := by
    have hcomp : jEss ≫ (indYonedaEssentialImage C κ hκ).ι = j :=
      toIndYonedaEssentialImage_ι C κ hκ
    have h1 := congrArg (fun u ↦ (u ≫ (indObjects C κ).ι).app (op ⦋0⦌) (pt i)) hcomp
    simpa only [f₀, Category.assoc, NatTrans.comp_app, types_comp_apply] using h1
  change (indObjects C κ).ι.app (op ⦋0⦌) (j.app (op ⦋0⦌) (pt 0)) =
    (indObjects C κ).ι.app (op ⦋0⦌) (j.app (op ⦋0⦌) (pt 1))
  rwa [hApp 0, hApp 1] at hEq

/-- The non-constant walking-arrow diagram `Δ[1] ⟶ Ind(Δ[1])` induced by `j`. -/
private def movingIndDiagram : I ⟶ (indObjects C κ : SSet.{1}) :=
  (uliftStdIso.{0, 1} ⦋1⦌).inv ≫ j

/-- Moving witness for **HTT Lemma 5.3.5.8(1)–(2)** on `C = Δ[1]`, `κ = ℵ₀`,
and `D = P(Δ[1])`:
- `f₀ : C⁰ ⟶ P(Δ[1])` separates `j(0)` and `j(1)` and admits a non-constant
  left Kan extension `f : Ind(Δ[1]) ⟶ P(Δ[1])` which is `ℵ₀`-continuous and
  satisfies both the pointwise and §4.3.3 left Kan characterizations;
- the non-constant walking-arrow diagram `Δ[1] ⟶ Ind(Δ[1])` has a colimit cone
  in `Ind(Δ[1])` that `f` preserves;
- conversely, the canonical inclusion `(indObjects C κ).ι : Ind(Δ[1]) ⟶ P(Δ[1])`
  is `ℵ₀`-continuous and hence is a left Kan extension of its restriction to `C⁰`. -/
theorem nonconstantIndKanExtension :
    ∃ (f : (indObjects C κ : SSet.{1}) ⟶ printedPresheaves C)
      (c : simplicialRightCone I ⟶ (indObjects C κ : SSet.{1})),
      (indYonedaEssentialImage C κ hκ).ι ≫ f = f₀ ∧
      f.app (op ⦋0⦌) (j.app (op ⦋0⦌) (pt 0)) ≠ f.app (op ⦋0⦌) (j.app (op ⦋0⦌) (pt 1)) ∧
      FullInclusionKanExtension.IsPointwiseLeftKan (indYonedaEssentialImageVertices C κ hκ) f ∧
      (FullInclusionKanExtension.identityLeftExtension
        (indYonedaEssentialImageVertices C κ hκ) f).IsLeftKan ∧
      IsSmallKappaContinuous.{1, 1, 0} f κ ∧
      simplicialRightConeDiagram.app I ≫ c = movingIndDiagram ∧
      IsColimitDiagram c ∧
      IsColimitDiagram (c ≫ f) ∧
      FullInclusionKanExtension.IsPointwiseLeftKan (indYonedaEssentialImageVertices C κ hκ)
        (indObjects C κ).ι ∧
      (FullInclusionKanExtension.identityLeftExtension
        (indYonedaEssentialImageVertices C κ hκ) (indObjects C κ).ι).IsLeftKan := by
  obtain ⟨f, hExt, hKan⟩ :=
    exists_isPointwiseLeftKan_indYonedaEssentialImage C hκ
      hasSmallKappaFilteredColimits_printedPresheaves_C f₀
  have hCont : IsSmallKappaContinuous.{1, 1, 0} f κ :=
    (isPointwiseLeftKan_indYonedaEssentialImage_iff_isSmallKappaContinuous C hκ f).1 hKan
  have hGenKan :
      (FullInclusionKanExtension.identityLeftExtension
        (indYonedaEssentialImageVertices C κ hκ) f).IsLeftKan :=
    (identityLeftExtension_indYonedaEssentialImage_isLeftKan_iff C hκ f).2 hCont
  have hNonconst :
      f.app (op ⦋0⦌) (j.app (op ⦋0⦌) (pt 0)) ≠ f.app (op ⦋0⦌) (j.app (op ⦋0⦌) (pt 1)) := by
    have hVal (i : Fin 2) :
        f.app (op ⦋0⦌) (j.app (op ⦋0⦌) (pt i)) =
          f₀.app (op ⦋0⦌) (jEss.app (op ⦋0⦌) (pt i)) := by
      have h1 : (jEss ≫ (indYonedaEssentialImage C κ hκ).ι ≫ f).app (op ⦋0⦌) (pt i) =
          (jEss ≫ f₀).app (op ⦋0⦌) (pt i) :=
        congrArg (fun u ↦ (jEss ≫ u).app (op ⦋0⦌) (pt i)) hExt
      have h2 : jEss ≫ (indYonedaEssentialImage C κ hκ).ι = j :=
        toIndYonedaEssentialImage_ι C κ hκ
      rw [← Category.assoc, h2] at h1
      simpa only [NatTrans.comp_app, types_comp_apply] using h1
    rw [hVal 0, hVal 1]
    exact f₀_endpoints_ne
  let : FunctorToTypes.Small.{0} I := fun _ ↦ small_of_injective stdSimplex.objEquiv.injective
  have hI : HigherToposTheory.IsKappaFiltered I κ :=
    (HigherToposTheory.isKappaFiltered_iff_shared I κ).2 (isKappaFiltered_stdSimplexOne hκ)
  obtain ⟨c, hBase, hColim⟩ :=
    (hasSmallKappaFilteredColimits_indObjects_indKanExtension C κ hκ).exists_colimit hI movingIndDiagram
  have hPres : IsColimitDiagram (c ≫ f) := hCont.preserves_colimit hI c hColim
  have hInclCont : IsSmallKappaContinuous.{1, 1, 0} (indObjects C κ).ι κ :=
    isSmallKappaContinuous_indObjects_ι C κ hκ
  have hInclKan :
      FullInclusionKanExtension.IsPointwiseLeftKan (indYonedaEssentialImageVertices C κ hκ)
        (indObjects C κ).ι :=
    (isPointwiseLeftKan_indYonedaEssentialImage_iff_isSmallKappaContinuous C hκ
      (indObjects C κ).ι).2 hInclCont
  have hInclGenKan :
      (FullInclusionKanExtension.identityLeftExtension
        (indYonedaEssentialImageVertices C κ hκ) (indObjects C κ).ι).IsLeftKan :=
    (identityLeftExtension_indYonedaEssentialImage_isLeftKan_iff C hκ
      (indObjects C κ).ι).2 hInclCont
  exact ⟨f, c, hExt, hNonconst, hKan, hGenKan, hCont, hBase, hColim, hPres, hInclKan, hInclGenKan⟩

end

end HigherToposTheory.Examples
