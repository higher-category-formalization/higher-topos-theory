module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter7.CoherentSpaceSheaves
public import Mathlib.Order.BoundedOrder.Basic

import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter6.SmallKanExtensionSections
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import all HigherToposTheory.Chapter5.FilteredSpaceLimitPreservation
import all HigherToposTheory.Chapter6.CoveringSievePlusConstruction
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter7.PullbackSquareFibres
import all HigherToposTheory.Chapter7.PosetConeCofinality

/-!
# Evaluation at the largest element and its right adjoint

Let `P` be a small partially ordered set with a largest element `⊤`. Evaluation at `⊤` of presheaves
of spaces on `P` has a right adjoint `R`. The presheaf `R(A)` has the value `A` at `⊤`, and its
values at all other elements of `P` are contractible: it is the right Kan extension of `A` from
`{⊤}`, and there is no element of `{⊤}` below another element of `P`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.CoveringSievePlus
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem isIso_evalAtVertex_of_subsingleton {A C : SSet.{u}} (a : A _⦋0⦌)
    [∀ d, Subsingleton (A.obj d)] : IsIso (evalAtVertex a C) := by
  let c : (Δ[0] : SSet.{u}) ⟶ A := SSet.const a
  have hc : IsIso c := by
    refine (NatTrans.isIso_iff_isIso_app c).2 fun d ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · have : Subsingleton ((Δ[0] : SSet.{u}).obj d) := by
        refine ⟨fun x y ↦ ?_⟩
        obtain ⟨n⟩ := d
        exact SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
      exact Function.injective_of_subsingleton _
    · exact fun y ↦ ⟨stdSimplex.const 0 0 d, Subsingleton.elim _ _⟩
  let x : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
  have h : evalAtVertex a C = (pre c).app C ≫ evalAtVertex x C := by
    rw [pre_app_comp_evalAtVertex]
    exact congrArg (evalAtVertex · C) (Subsingleton.elim _ _)
  have : IsIso ((pre c).app C) := by
    refine ⟨(pre (inv c)).app C, ?_, ?_⟩
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.inv_hom_id, MonoidalClosed.pre_id,
        NatTrans.id_app]
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.hom_inv_id, MonoidalClosed.pre_id,
        NatTrans.id_app]
  have := isIso_evalAtVertex_point (C := C) x
  rw [h]
  infer_instance

private theorem isIso_of_isIso_of_comp_id {D : Type*} [Category* D] {a b : D} {f : a ⟶ b}
    {g : b ⟶ a} [IsIso g] (h : f ≫ g = 𝟙 a) : IsIso f :=
  ⟨g, h, by rw [← cancel_mono g, Category.assoc, h, Category.comp_id, Category.id_comp]⟩

/-- **The right adjoint of the evaluation at the largest element.** -/
theorem exists_rightAdjoint_evalAtVertex_top {P : Type (u + 1)} [PartialOrder P] [OrderTop P]
    [Small.{u} P] :
    ∃ R : spaces.{u} ⟶ (ihom (nerve Pᵒᵖ)).obj spaces.{u},
      IsQuasicategoryLeftAdjoint (evalAtVertex (posetOpVertex (⊤ : P)) spaces.{u}) R ∧
      R ≫ evalAtVertex (posetOpVertex (⊤ : P)) spaces.{u} = 𝟙 _ ∧
      ∀ v p, p ≠ (⊤ : P) → IsFinal spaces.{u}
        (((functionSpaceVertexEquiv _ spaces.{u}).symm (R.app (op ⦋0⦌) v)).app (op ⦋0⦌)
          (posetOpVertex p)) := by
  let B := nerve Pᵒᵖ
  let T : P → Prop := (· = ⊤)
  let : FunctorToTypes.Small.{u} B := small_nerve_op
  let A := (fullSubcategory B (posetObjProp T) : SSet.{u + 1})
  let i : A ⟶ B := (fullSubcategory B (posetObjProp T)).ι
  let : ((ihom A).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom B).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨R, hR, hs, hp⟩ := exists_rightKanSection (X := spaces.{u}) (posetObjProp T)
    fun {_} _ d ↦ exists_colimitDiagram_spaces_op d
  let a : A _⦋0⦌ := (posetFullIso T).hom.app (op ⦋0⦌) (posetOpVertex (⟨⊤, rfl⟩ : posetSub T))
  have hsub (d) : Subsingleton (A.obj d) := by
    have : Subsingleton ((nerve (posetSub T)ᵒᵖ).obj d) := by
      refine ⟨fun x y ↦ ComposableArrows.ext (fun j ↦ ?_) fun _ _ ↦ Subsingleton.elim _ _⟩
      exact Opposite.unop_injective (Subtype.ext ((x.obj j).unop.2.trans (y.obj j).unop.2.symm))
    exact (((posetFullIso T).app d).toEquiv.symm.injective).subsingleton
  have ha : IsIso (evalAtVertex a spaces.{u}) := isIso_evalAtVertex_of_subsingleton a
  let e := asIso (evalAtVertex a spaces.{u})
  have hev : evalAtVertex (posetOpVertex (⊤ : P)) spaces.{u} = (pre i).app spaces.{u} ≫ e.hom := by
    rw [asIso_hom, pre_app_comp_evalAtVertex]
    refine congrArg (evalAtVertex · spaces.{u}) ?_
    have h := ConcreteCategory.congr_hom (congr_app (posetFullIso_hom_ι T) (op ⦋0⦌))
      (posetOpVertex (⟨⊤, rfl⟩ : posetSub T))
    exact (h.trans (ComposableArrows.ext₀ rfl)).symm
  refine ⟨e.inv ≫ R, ?_, ?_, fun v p hne ↦ ?_⟩
  · rw [hev]
    exact isQuasicategoryLeftAdjoint_comp _ _ _ _ hR (isQuasicategoryLeftAdjoint_trivial_section
      (trivialKanFibrations.of_isIso e.hom) e.inv e.inv_hom_id)
  · rw [hev, Category.assoc, ← Category.assoc R]
    exact (congrArg (fun t ↦ e.inv ≫ t ≫ e.hom) hs).trans (by
      rw [Category.id_comp, e.inv_hom_id])
  · have : IsEmpty (posetSubBelow T p) := ⟨fun x ↦ hne (top_le_iff.1 (x.2.2.symm.le.trans x.2.1))⟩
    refine (isFinal_iff_isLimitDiagram_posetCone_empty T _ p).2 ?_
    exact (isLimitDiagram_inducedRightCommaCone_iff_posetCone T _ p).1
      (hp (e.inv.app (op ⦋0⦌) v) (posetOpVertex p))

/-- **Diagrams extended from the largest element.** Let `R` be a right adjoint of the evaluation at
`⊤` as in `exists_rightAdjoint_evalAtVertex_top`. A presheaf `F` on `P` whose values at all elements
different from `⊤` are contractible is equivalent to `R(F(⊤))`. -/
theorem nonempty_iso_rightAdjoint_evalAtVertex_top {P : Type (u + 1)} [PartialOrder P] [OrderTop P]
    {R : spaces.{u} ⟶ (ihom (nerve Pᵒᵖ)).obj spaces.{u}}
    (hR : IsQuasicategoryLeftAdjoint (evalAtVertex (posetOpVertex (⊤ : P)) spaces.{u}) R)
    (hs : R ≫ evalAtVertex (posetOpVertex (⊤ : P)) spaces.{u} = 𝟙 _)
    (hfin : ∀ v p, p ≠ (⊤ : P) → IsFinal spaces.{u}
      (((functionSpaceVertexEquiv _ spaces.{u}).symm (R.app (op ⦋0⦌) v)).app (op ⦋0⦌)
        (posetOpVertex p)))
    (F : nerve Pᵒᵖ ⟶ spaces.{u})
    (hF : ∀ p, p ≠ (⊤ : P) → IsFinal spaces.{u} (F.app (op ⦋0⦌) (posetOpVertex p))) :
    Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv _ spaces.{u} F) ≅
      HomotopyCategory.mk (R.app (op ⦋0⦌) (F.app (op ⦋0⦌) (posetOpVertex ⊤)))) := by
  let D := (ihom (nerve Pᵒᵖ)).obj spaces.{u}
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  let ev : D ⟶ spaces.{u} := evalAtVertex (posetOpVertex (⊤ : P)) spaces.{u}
  let v : D _⦋0⦌ := functionSpaceVertexEquiv _ spaces.{u} F
  obtain ⟨adj⟩ := hR.nonempty_adjunction
  have hev (w : (nerve Pᵒᵖ) _⦋0⦌) : (evalAtVertex w spaces.{u}).app (op ⦋0⦌) v =
      F.app (op ⦋0⦌) w := eval_functionSpaceVertex F w
  have hcomp : mapHomotopyCategory R ⋙ mapHomotopyCategory ev = 𝟭 _ := by
    have h₁ : mapHomotopyCategory (R ≫ ev) = mapHomotopyCategory R ⋙ mapHomotopyCategory ev :=
      congrArg CategoryTheory.Cat.Hom.toFunctor (SSet.hoFunctor.map_comp R ev)
    have h₂ : mapHomotopyCategory (𝟙 spaces.{u}) = 𝟭 _ :=
      congrArg CategoryTheory.Cat.Hom.toFunctor (SSet.hoFunctor.map_id spaces.{u})
    exact h₁.symm.trans ((congrArg mapHomotopyCategory hs).trans h₂)
  have hcounit : IsIso adj.counit := adj.isIso_counit_of_iso (eqToIso hcomp)
  have hunit : IsIso ((mapHomotopyCategory ev).map (adj.unit.app (HomotopyCategory.mk v))) :=
    isIso_of_isIso_of_comp_id (adj.left_triangle_components (HomotopyCategory.mk v))
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (adj.unit.app (HomotopyCategory.mk v))
  change Edge v (R.app (op ⦋0⦌) (ev.app (op ⦋0⦌) v)) at e
  have hiso : IsIso (homMk e) := by
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff e).2 fun w ↦ ?_
    obtain ⟨p, rfl⟩ : ∃ p, posetOpVertex p = w := ⟨(nerveEquiv w).unop, ComposableArrows.ext₀ rfl⟩
    by_cases hp : p = ⊤
    · subst hp
      rw [← he] at hunit
      exact hunit
    · refine isIso_homMk_of_isFinal ?_ ?_ _
      · exact (hev _).symm ▸ hF p hp
      · have h := hfin (ev.app (op ⦋0⦌) v) p hp
        rw [← evalAtVertex_app_zero] at h
        exact h
  have h : HomotopyCategory.mk v ≅ HomotopyCategory.mk (R.app (op ⦋0⦌) (ev.app (op ⦋0⦌) v)) :=
    @asIso _ _ _ _ (homMk e) hiso
  exact ⟨h ≪≫ eqToIso (congrArg (fun a ↦ HomotopyCategory.mk (R.app (op ⦋0⦌) a))
    (hev (posetOpVertex ⊤)))⟩

end

end HigherToposTheory
