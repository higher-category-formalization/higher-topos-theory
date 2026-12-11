module

public import HigherToposTheory.Chapter2.QuasicategoryKanCriterion
import HigherToposTheory.Chapter2.LeftAnodyneProducts
import HigherToposTheory.Chapter2.OrdinaryAnodyneProducts

import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct

/-!
# One-sided fibrations over Kan complexes

HTT Lemma 2.1.3.3 (April 9, 2017, printed p. 66, PDF p. 84) says
that a left fibration over a Kan complex is a Kan fibration. As in the
source proof, the pullback-hom for an anodyne inclusion is a left fibration
and both restrictions to the common base are trivial Kan fibrations.
The vertex lift is found by lifting a single edge over the constant base
edge. Simplicial reversal gives the right-fibration statement.

Keima Akasaka's [companion theorem](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/OneSidedFibrationsKanBase.lean)
uses relative outer horn filling. This proof uses the Book's pullback-hom,
ordinary anodyne pushout-products and terminal Kan criterion.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

private def boundaryZeroIsInitial : IsInitial (∂Δ[0] : SSet.{u}) := by
  rw [boundary_zero]
  exact Subcomplex.isInitialBot

private def boundaryOneDesc {Z : SSet.{u}} (v₀ v₁ : (Δ[0] : SSet.{u}) ⟶ Z) :
    { f : (∂Δ[1] : SSet.{u}) ⟶ Z // boundary.ι (1 : Fin 2) ≫ f = v₀ ∧
        boundary.ι (0 : Fin 2) ≫ f = v₁ } := by
  let h : Subcomplex.BicartSq (⊥ : (Δ[1] : SSet.{u}).Subcomplex)
      (stdSimplex.face {1}ᶜ) (stdSimplex.face {0}ᶜ) (boundary 1) := by
    constructor
    · rw [boundary_eq_iSup]
      apply le_antisymm
      · exact sup_le (le_iSup (fun i : Fin 2 ↦ stdSimplex.face {i}ᶜ) 1)
          (le_iSup (fun i : Fin 2 ↦ stdSimplex.face {i}ᶜ) 0)
      · exact iSup_le (Fin.forall_fin_two.2 ⟨le_sup_right, le_sup_left⟩)
    · rw [stdSimplex.face_inter_face]
      have h : ({(1 : Fin 2)}ᶜ ⊓ {(0 : Fin 2)}ᶜ : Finset (Fin 2)) = ∅ := by decide
      rw [h, stdSimplex.face_empty]
  let f₀ := (stdSimplex.faceSingletonComplIso (1 : Fin 2)).inv ≫ v₀
  let f₁ := (stdSimplex.faceSingletonComplIso (0 : Fin 2)).inv ≫ v₁
  let f := h.isPushout.desc f₀ f₁ (Subcomplex.isInitialBot.hom_ext _ _)
  refine ⟨f, ?_, ?_⟩
  · rw [← cancel_epi (stdSimplex.faceSingletonComplIso (1 : Fin 2)).inv, ← Category.assoc,
      boundary.faceSingletonComplIso_inv_ι]
    exact h.isPushout.inl_desc _ _ _
  · rw [← cancel_epi (stdSimplex.faceSingletonComplIso (0 : Fin 2)).inv, ← Category.assoc,
      boundary.faceSingletonComplIso_inv_ι]
    exact h.isPushout.inr_desc _ _ _

private theorem exists_vertex_lift_of_trivial_composite {V U W : SSet.{u}}
    {q : V ⟶ U} {r : U ⟶ W} (hq : IsLeftFibration q)
    (hr : trivialKanFibrations r) (hrq : trivialKanFibrations (q ≫ r))
    (z : (Δ[0] : SSet.{u}) ⟶ U) : ∃ x : (Δ[0] : SSet.{u}) ⟶ V, x ≫ q = z := by
  let s : CommSq (boundaryZeroIsInitial.to V) (boundary 0).ι (q ≫ r) (z ≫ r) :=
    ⟨boundaryZeroIsInitial.hom_ext _ _⟩
  let : s.HasLift := (hrq _ (modelCategoryQuillen.boundary_ι_mem_I 0)).sq_hasLift s
  let x := s.lift
  obtain ⟨f, h₀, h₁⟩ := boundaryOneDesc (x ≫ q) z
  let c : (Δ[1] : SSet.{u}) ⟶ W := stdSimplex.isTerminalObj₀.from _ ≫ z ≫ r
  have hc (i : Fin 2) : stdSimplex.δ i ≫ c = z ≫ r := by
    have h := stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ i ≫
      stdSimplex.isTerminalObj₀.from _) (𝟙 _)
    change stdSimplex.δ i ≫ stdSimplex.isTerminalObj₀.from (Δ[0 + 1] : SSet) ≫ z ≫ r = _
    rw [← Category.assoc, h, Category.id_comp]
  let t : CommSq f (boundary 1).ι r c := ⟨by
    apply boundary.hom_ext
    intro j
    rw [boundary.ι_ι_assoc, hc, ← Category.assoc]
    have h : ∀ k : Fin 2, (boundary.ι k ≫ f) ≫ r = z ≫ r :=
      Fin.forall_fin_two.2 ⟨congrArg (fun a ↦ a ≫ r) h₁, by rw [h₀, Category.assoc]; exact s.fac_right⟩
    exact h j⟩
  let : t.HasLift := (hr _ (modelCategoryQuillen.boundary_ι_mem_I 1)).sq_hasLift t
  have ht (j : Fin 2) : stdSimplex.δ j ≫ t.lift = boundary.ι j ≫ f := by
    rw [← boundary.ι_ι, Category.assoc, t.fac_left]
  let a : CommSq x (stdSimplex.δ (1 : Fin 2)) q t.lift := ⟨((ht 1).trans h₀).symm⟩
  let : a.HasLift := ((HasLiftingProperty.iff_of_arrow_iso_left sourceHornInclusionIso q).2
    (hq 0 0 (by decide))).sq_hasLift a
  exact ⟨stdSimplex.δ (0 : Fin 2) ≫ a.lift, by
    rw [Category.assoc, a.fac_right, ht, h₁]⟩


private theorem exponentRestriction_trivial {A B Z : SSet.{u}} {i : A ⟶ B}
    (hi : anodyneExtensions i) [Z.KanComplex] :
    trivialKanFibrations ((MonoidalClosed.pre i).app Z) := by
  rw [show trivialKanFibrations = (MorphismProperty.monomorphisms SSet.{u}).rlp from
    SSet.rlp_monomorphisms.symm]
  intro C D j hj
  have : Mono j := hj
  have hf : Fibration (terminalIsTerminal.from Z) :=
    (isFibrant_iff_of_isTerminal _ terminalIsTerminal).1 (inferInstance : Z.KanComplex)
  exact (Arrow.PushoutProduct.hasLiftingProperty_mk_isTerminal_iff terminalIsTerminal).1
    ((anodyneExtensions_pushoutProduct hi j) _ ((HomotopicalAlgebra.fibration_iff _).1 hf))

private theorem hasLiftingProperty_anodyne_of_kanComplexes {A B X Y : SSet.{u}}
    (i : A ⟶ B) [Mono i] (hi : anodyneExtensions i) [X.KanComplex] [Y.KanComplex]
    (p : X ⟶ Y) (hp : IsLeftFibration p) : HasLiftingProperty i p := by
  let P := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p
  apply (HasLiftingProperty.iff_of_arrow_iso_left
    (Arrow.PushoutProduct.isInitialIsTerminalIso (Arrow.mk i) boundaryZeroIsInitial
      stdSimplex.isTerminalObj₀) p).1
  apply Arrow.PushoutProduct.hasLiftingProperty_mk_iff.2
  refine ⟨fun {s z} _ ↦ ?_⟩
  change (Δ[0] : SSet.{u}) ⟶ P.pt at z
  have hq : IsLeftFibration P.π := isLeftFibration_pullbackHom i p hp
  have hr : trivialKanFibrations P.fst :=
    MorphismProperty.of_isPullback P.isPullback.flip (exponentRestriction_trivial hi)
  have hrq : trivialKanFibrations (P.π ≫ P.fst) := by
    rw [P.π_fst]
    exact exponentRestriction_trivial hi
  obtain ⟨x, hx⟩ := exists_vertex_lift_of_trivial_composite hq hr hrq z
  exact CommSq.HasLift.mk' ⟨x, boundaryZeroIsInitial.hom_ext _ _, hx⟩

/-- A left fibration over a Kan complex is a Kan fibration (HTT Lemma 2.1.3.3). -/
theorem fibration_of_isLeftFibration_of_kanComplex {X Y : SSet.{u}} [Y.KanComplex]
    (p : X ⟶ Y) (hp : IsLeftFibration p) : Fibration p := by
  let : X.KanComplex := (isLeftFibration_terminal_iff_kanComplex X).1 (by
    rw [show terminal.from X = p ≫ terminal.from Y from terminalIsTerminal.hom_ext _ _]
    intro n i hi
    have := hp n i hi
    have := (isLeftFibration_terminal_iff_kanComplex Y).2 inferInstance n i hi
    infer_instance)
  apply (fibration_iff_isLeftFibration_and_isRightFibration p).2
  exact ⟨hp, fun n i _ ↦ hasLiftingProperty_anodyne_of_kanComplexes _ (anodyneExtensions.horn_ι i) p hp⟩

/-- A right fibration over a Kan complex is a Kan fibration. -/
theorem fibration_of_isRightFibration_of_kanComplex {X Y : SSet.{u}} [Y.KanComplex]
    (p : X ⟶ Y) (hp : IsRightFibration p) : Fibration p := by
  have h := fibration_of_isLeftFibration_of_kanComplex (SSet.opFunctor.map p)
    ((isRightFibration_iff_op_isLeftFibration p).1 hp)
  exact (fibration_iff_isLeftFibration_and_isRightFibration p).2
    ⟨(isLeftFibration_iff_op_isRightFibration p).2
      ((fibration_iff_isLeftFibration_and_isRightFibration _).1 h).2, hp⟩

end

end HigherToposTheory
