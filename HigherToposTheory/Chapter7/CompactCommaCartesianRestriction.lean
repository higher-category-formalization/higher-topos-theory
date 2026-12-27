module

public import HigherToposTheory.Chapter7.CompactCommaReindexing
public import HigherToposTheory.Chapter5.PresentableRightLimitSections
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne

/-!
# Finite colimits and restriction of compact comma Cartesian sections

Evaluation of the Cartesian section category at a slice object is homotopic
to evaluation at the identity followed by the actual associated reindexing.
This compares the restriction map with reindexing at the final vertices.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.SliceClassification (sliceOver sliceProj)
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem isColimitDiagram_comp_cartesianSectionsEvaluation_iff {K A S : SSet.{u + 1}}
    {p : A ⟶ S} (hp : IsCartesianFibration p) (s : S _⦋0⦌) (hs : IsFinal S s)
    (c : simplicialRightCone K ⟶ (cartesianSections p : SSet.{u + 1})) :
    IsColimitDiagram (c ≫ cartesianSectionsEvaluation p s) ↔ IsColimitDiagram c := by
  let e := cartesianSectionsEvaluation p s
  have he := trivialKanFibrations_cartesianSectionsEvaluation_of_rightAnodyne p hp s
    hs.rightAnodyneExtensions_point
  have hrlp : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp e := by
    rwa [← trivialKanFibrations_eq_rlp_monomorphisms]
  let : InnerFibration p := hp.innerFibration
  let : (pullback p (SSet.const (X := Δ[0]) s)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  let : InnerFibration e := by
    rw [SSet.innerFibration_iff]
    intro A B i hi
    cases hi with
    | intro _ _ _ => exact hrlp _ (MorphismProperty.monomorphisms.infer_property _)
  let := quasicategory_of_innerFibration e
  exact isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalence_of_rlp_monomorphisms hrlp) c

set_option backward.isDefEq.respectTransparency false in
/-- For the Cartesian sections of the compact comma over `sliceOver U`, the two evaluations
along an actual slice edge are related by its associated Cartesian reindexing functor. The
constructed functor preserves finite colimits and the evaluation comparison is a homotopy. -/
theorem exists_preservingReindexing_compactCommaCartesianSliceEvaluation {Y : SSet.{u + 1}}
    [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) (U F : Y _⦋0⦌)
    (a : (Δ[1] : SSet.{u + 1}) ⟶ sliceOver U) :
    let p := compactArrowPointCommaBase Y F
    let b := sliceProj U
    let q := pullback.snd p b
    let w := (IsPullback.of_hasPullback p b).w
    let e := a ≫ b
    ∃ g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0),
      (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g ∧ PreservesFiniteColimits g ∧
      AreHomotopic (cartesianSectionsEvaluation q (a.app _ (stdSimplex.obj₀Equiv.symm 1)) ≫
        CartesianSections.fiberMap q w (a.app _ (stdSimplex.obj₀Equiv.symm 1)) ≫ g)
        (cartesianSectionsEvaluation q (a.app _ (stdSimplex.obj₀Equiv.symm 0)) ≫
          CartesianSections.fiberMap q w (a.app _ (stdSimplex.obj₀Equiv.symm 0))) := by
  intro p b q w e
  have hp := isCartesianFibration_compactArrowPointCommaBase hY F
  let : InnerFibration p := hp.innerFibration
  let (i : Fin 2) : (pullback p (edgeEndpointPoint e i)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p (edgeEndpointPoint e i))
  obtain ⟨g, hg⟩ := (IntervalCorrespondence.ofEdge p e).exists_isAssociatedRight
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hp)
  have hHom := areHomotopic_cartesianSectionsEvaluation_of_isAssociatedRight q hp w
    (fun k hk ↦ (hp.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p b) k).1 hk)
    a g hg
  exact ⟨g, hg, preservesFiniteColimits_compactCommaFiber_reindexing hY F e g hg, hHom⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual restriction map of compact comma Cartesian sections from a slice to a base
with a final vertex preserves finite colimits. This applies to restriction along maps
between slices; the target is the strict pulled back fibration. -/
theorem preservesFiniteColimits_compactCommaCartesianSliceRestriction {Y S : SSet.{u + 1}}
    [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) (U F : Y _⦋0⦌)
    (i : S ⟶ sliceOver U) (s : S _⦋0⦌) (hs : IsFinal S s) :
    let p := compactArrowPointCommaBase Y F
    let b := sliceProj U
    let q := pullback.snd p b
    let hq := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p b)
      (isCartesianFibration_compactArrowPointCommaBase hY F)
    PreservesFiniteColimits (cartesianSectionsRestriction q hq i) := by
  intro p b q hq K hK c hc
  let r := cartesianSectionsRestriction q hq i
  let q' := pullback.snd q i
  let hq' := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q i) hq
  let x := i.app (op ⦋0⦌) s
  let t := SliceClassification.sliceOne U
  let w := (IsPullback.of_hasPullback p b).w
  let f₀ := CartesianSections.fiberMap q w x
  let f₁ := CartesianSections.fiberMap q w t
  let j := (strictFiberPullbackIso q i s).hom
  let : InnerFibration p := (isCartesianFibration_compactArrowPointCommaBase hY F).innerFibration
  let : InnerFibration q := hq.innerFibration
  let : InnerFibration q' := hq'.innerFibration
  have (a : Δ[0] ⟶ Y) : (pullback p a).Quasicategory := quasicategory_of_innerFibration (pullback.snd p a)
  have (a : Δ[0] ⟶ sliceOver U) : (pullback q a).Quasicategory := quasicategory_of_innerFibration (pullback.snd q a)
  let : (pullback q' (SSet.const (X := Δ[0]) s)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  let : IsIso f₀ := CartesianSections.isIso_fiberMap q (IsPullback.of_hasPullback p b) x
  let : IsIso f₁ := CartesianSections.isIso_fiberMap q (IsPullback.of_hasPullback p b) t
  have hFinal : IsFinal (sliceOver U) t := isFinal_overcategoryVertex_id U
  obtain ⟨f, hf₀, hf₁⟩ := hFinal.exists_hom x
  let a := SSet.yonedaEquiv.symm f
  have ha₀ : a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
    have h : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ a) = x := by
      rw [stdSimplex.yonedaEquiv_δ_comp]
      simpa only [a, Equiv.apply_symm_apply] using hf₀
    rwa [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at h
  have ha₁ : a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = t := by
    have h : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ a) = t := by
      rw [stdSimplex.yonedaEquiv_δ_comp]
      simpa only [a, Equiv.apply_symm_apply] using hf₁
    rwa [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at h
  obtain ⟨g, _, hg, hHom⟩ := exists_preservingReindexing_compactCommaCartesianSliceEvaluation hY U F a
  have hMove : ∃ g', PreservesFiniteColimits g' ∧
      AreHomotopic (cartesianSectionsEvaluation q (a.app _ (stdSimplex.obj₀Equiv.symm 1)) ≫
        CartesianSections.fiberMap q w (a.app _ (stdSimplex.obj₀Equiv.symm 1)) ≫ g')
        (cartesianSectionsEvaluation q (a.app _ (stdSimplex.obj₀Equiv.symm 0)) ≫
          CartesianSections.fiberMap q w (a.app _ (stdSimplex.obj₀Equiv.symm 0))) := ⟨g, hg, hHom⟩
  rw [ha₀, ha₁] at hMove
  obtain ⟨g, hg, hHom⟩ := hMove
  have ht := (isColimitDiagram_comp_cartesianSectionsEvaluation_iff hq t (isFinal_overcategoryVertex_id U) c).2 hc
  have ht' := (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso f₁) (c ≫ cartesianSectionsEvaluation q t)).2 ht
  have hx := (isColimitDiagram_iff_of_areHomotopic (hHom.comp_left c)).1 (by
    simpa only [Category.assoc] using hg K _ ht')
  have hx' : IsColimitDiagram (c ≫ cartesianSectionsEvaluation q x) := by
    apply (isColimitDiagram_comp_iff_of_categoricalEquivalences (categoricalEquivalences.of_isIso f₀) _).1
    simpa only [Category.assoc] using hx
  apply (isColimitDiagram_comp_cartesianSectionsEvaluation_iff hq' s hs _).1
  apply (isColimitDiagram_comp_iff_of_categoricalEquivalences (categoricalEquivalences.of_isIso j) _).1
  simpa only [Category.assoc, r, j, cartesianSectionsRestriction_comp_evaluation q hq i s] using hx'

end

end HigherToposTheory
