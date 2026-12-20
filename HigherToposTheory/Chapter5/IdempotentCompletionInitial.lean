module

public import HigherToposTheory.Chapter2.StrongInitiality
public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
public import HigherToposTheory.Chapter4.RetractInnerAnodyne

import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.InfinityColimits
import all HigherToposTheory.Chapter4.Idempotents
import all HigherToposTheory.Chapter4.RetractInnerAnodyne
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# An initial object in an idempotent completion

[HTT Lemma 5.1.4.5, April 9, 2017, pp. 322–323](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=340).
A fully faithful functor is a categorical equivalence onto its full vertex image.
A retraction supplies an edge from an image vertex to the initial vertex. The
pullback of the initial undercategory projects by a trivial Kan fibration to
the full image. Restriction along the edge factors this projection through the
undercategory of the chosen image vertex, using the Book’s existing weak
contractibility theorem for point undercategories.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsInitial rightAnodyneExtensions_terminalEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem isWeaklyContractible_fullSubcategory_of_edge {D : SSet.{u}} [D.Quasicategory]
    (P : ObjectProperty D.HomotopyCategory)
    (a : (fullSubcategory D P : SSet.{u}) _⦋0⦌) {z : D _⦋0⦌}
    (hz : IsInitial D z) (e : (Δ[1] : SSet.{u}) ⟶ D)
    (ha : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const a ≫ (fullSubcategory D P).ι)
    (he : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const z) :
    IsWeaklyContractible (fullSubcategory D P : SSet.{u}) := by
  let F := fullSubcategory D P
  let target := stdSimplex.δ (0 : Fin 2) ≫ e
  let π := simplicialUndercategoryProjection target
  let T := pullback π F.ι
  let b : T ⟶ (F : SSet.{u}) := pullback.snd π F.ι
  let r := simplicialUndercategoryChange (r := target) e (stdSimplex.δ (0 : Fin 2)) (𝟙 D)
    (by simp [target])
  have hπ : trivialKanFibrations π := by
    change trivialKanFibrations (simplicialUndercategoryProjection target)
    rw [show target = SSet.const z from he]
    exact (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection z).1 hz
  have hb : trivialKanFibrations b := trivialKanFibrations.of_isPullback
    (IsPullback.of_hasPullback π F.ι) hπ
  have hr : trivialKanFibrations r := trivialKanFibrations_simplicialUndercategoryRestrict _
    ((isRightAnodyne_iff_rightAnodyneExtensions _).2 rightAnodyneExtensions_terminalEndpoint) e
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations hr
  let p : (Δ[0] : SSet.{u}) ⟶ (F : SSet.{u}) := SSet.const a
  let t := simplicialUndercategoryChange (r := p ≫ F.ι) e (stdSimplex.δ (1 : Fin 2))
    (𝟙 D) (by simpa only [Category.comp_id] using ha)
  let g := pullback.fst π F.ι ≫ s ≫ t
  have hproj : g ≫ simplicialUndercategoryProjection (p ≫ F.ι) = b ≫ F.ι := by
    have hrπ : r ≫ π = simplicialUndercategoryProjection e := by
      simp only [r, π, simplicialUndercategoryChange_projection, Category.comp_id]
    calc
      _ = pullback.fst π F.ι ≫ s ≫ simplicialUndercategoryProjection e := by
        simp only [g, t, Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id]
      _ = pullback.fst π F.ι ≫ π := by rw [← hrπ, ← Category.assoc s r, hs, Category.id_comp]
      _ = b ≫ F.ι := pullback.condition
  have hp := isPullback_simplicialUndercategory_fullSubcategory P p
  obtain ⟨l, _, hl⟩ := hp.exists_lift g b hproj
  obtain ⟨v, hv⟩ := exists_section_of_trivialKanFibrations hb
  exact IsWeaklyContractible.of_retract (v ≫ l) (simplicialUndercategoryProjection p)
    (by rw [Category.assoc, hl, hv]) (isWeaklyContractible_simplicialUndercategory_vertex a)

/-- A fully faithful functor into a quasicategory with initial vertex `z` has
weakly contractible domain if an edge runs from an image vertex to `z`. -/
theorem isWeaklyContractible_of_fullyFaithful_of_edge_to_initial
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) (hf : SimplicialMap.IsFullyFaithful f) (x : C _⦋0⦌)
    {z : D _⦋0⦌} (hz : IsInitial D z) (e : (Δ[1] : SSet.{u}) ⟶ D)
    (hsource : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const (f.app (op ⦋0⦌) x))
    (htarget : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const z) : IsWeaklyContractible C := by
  let F := fullVertexImage f
  let a := (toFullVertexImage f).app (op ⦋0⦌) x
  have hF : IsWeaklyContractible (F : SSet.{u}) := by
    refine isWeaklyContractible_fullSubcategory_of_edge _ a hz e (hsource.trans ?_) htarget
    rw [SSet.const_comp]
    exact congrArg SSet.const (ConcreteCategory.congr_hom
      (congr_app (toFullVertexImage_ι f) (op ⦋0⦌)) x).symm
  have hq := (isCategoricalEquivalence_toFullVertexImage_iff f).2 hf
  have hw :=
    LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 hq)
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 hw)).2 hF

/-- **HTT Lemma 5.1.4.5.** If a fully faithful functor presents an idempotent
completion with an initial vertex, its original domain is weakly contractible.
A retract in the homotopy category gives a weak retraction diagram by HTT
Remark 4.4.5.5. Its retraction edge supplies the contraction. The argument
uses density at the initial vertex alone. -/
theorem isWeaklyContractible_of_fullyFaithful_of_retractDense
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) (hf : SimplicialMap.IsFullyFaithful f)
    (hdense : ∀ y : D _⦋0⦌, ∃ x : C _⦋0⦌, Nonempty
      (Retract (HomotopyCategory.mk y) (HomotopyCategory.mk (f.app (op ⦋0⦌) x))))
    {z : D _⦋0⦌} (hz : IsInitial D z) : IsWeaklyContractible C := by
  obtain ⟨x, ⟨ρ⟩⟩ := hdense z
  obtain ⟨R, hY, hX, _, _⟩ := exists_weakRetractionDiagram_of_retract ρ
  let r := stdSimplex.δ (0 : Fin 3) ≫ retractSimplexToRet
  refine isWeaklyContractible_of_fullyFaithful_of_edge_to_initial f hf x hz (r ≫ R) ?_ ?_
  · rw [← hX]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, WeakRetractionDiagram.objX]
    apply congrArg (fun v : (Ret.{u} : SSet.{u}) _⦋0⦌ ↦ R.app (op ⦋0⦌) v)
    apply Subtype.ext
    exact ComposableArrows.ext₀ rfl
  · rw [← hY]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, WeakRetractionDiagram.objY]
    apply congrArg (fun v : (Ret.{u} : SSet.{u}) _⦋0⦌ ↦ R.app (op ⦋0⦌) v)
    apply Subtype.ext
    exact ComposableArrows.ext₀ rfl

end HigherToposTheory
