module

import all HigherToposTheory.Chapter5.EnrichedProductExtensionCofibrancy
import all HigherToposTheory.Chapter4.FirstFiberWeakEquivalence
import all HigherToposTheory.Chapter2.CoherentDiagramColimits
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-! A generating boundary attachment with a moving enriched envelope arrow. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.EnrichedCategory Opposite
open scoped Simplicial MonoidalCategory

namespace HigherToposTheory.EnrichedProductReflection

open Diagram SimplicialPresheafDiagram

private def vertices (A : Type) : SSet.{0} where
  obj n := Fin (n.unop.len + 1) → A
  map d := ↾fun v i ↦ v (d.unop.toOrderHom i)
  map_id _ := rfl
  map_comp _ _ := rfl

local instance : EnrichedCategory SSet.{0} PUnit where
  Hom _ _ := vertices (Bool → Bool)
  id _ := { app _ := ↾fun _ _ ↦ id, naturality _ _ _ := rfl }
  comp _ _ _ := { app _ := ↾fun p i ↦ p.2 i ∘ p.1 i, naturality _ _ _ := rfl }
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ := rfl

private abbrev C : SmallSimplicialCategory.{0} := EnrichedCat.of SSet.{0} PUnit
private abbrev c : C := PUnit.unit
private abbrev G := (freeAt c).obj (SSet.boundary 1 : SSet.{0})
private abbrev P := (freeAt c).obj (Δ[1] : SSet.{0})
private abbrev b : (SSet.boundary 1 : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) := (SSet.boundary 1).ι
private abbrev i : G ⟶ P := (freeAt c).map b

private theorem attached : IsPushout i (𝟙 G) (𝟙 P) i :=
  (IsPushout.of_id_fst (f := i)).flip

private theorem boundary_injective (n : SimplexCategoryᵒᵖ) : Function.Injective (b.app n) :=
  (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app b).mp inferInstance n)

/-- This is an actual generator in the projective lifting class. -/
example : projectiveCofibrations C i :=
  freeAt_map_projectiveCofibration b c

private abbrev X : Family.NonemptyFamily C := ⟨⟨3, fun _ ↦ c⟩, by decide⟩
private abbrev Y : Family.NonemptyFamily C := ⟨⟨2, fun _ ↦ c⟩, by decide⟩
private abbrev n : SimplexCategoryᵒᵖ := op ⦋1⦌

private def moving : Family.SurjArrow X Y n :=
  ⟨⟨fun p ↦ if p = 1 then 1 else 0, fun p t ↦ if p = 0 ∧ t = 1 then Bool.not else id⟩, by
    intro q
    fin_cases q
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩⟩

private abbrev edge : (Δ[1] : SSet.{0}).obj n := SSet.stdSimplex.objMk OrderHom.id

private def freshEdge : NewLabel b n :=
  ⟨edge, fun ⟨z, hz⟩ ↦ by
    change z.val = edge at hz
    apply SSet.stdSimplex.notMem_boundary 1
    change edge ∈ (SSet.boundary 1).obj n
    rw [← hz]
    exact z.property⟩

private def input (p : Fin Y.val.size) : (P.presheaf.value (Y.val.obj p)).obj n :=
  (edge, identity c n)

private def output : ∀ p : Fin X.val.size, (P.presheaf.value (X.val.obj p)).obj n :=
  (extensionValueIso P X).hom.app n
    (act (E P) moving ((extensionValueIso P Y).inv.app n input))

/-- The literal action differs at the two vertices on a coordinate over the new edge. -/
example : (output 0).2 0 false = false ∧ (output 0).2 1 false = true := by
  have hh := E_act P moving input 0
  change output 0 = _ at hh
  rw [hh]
  change (act P (moving.val.hom 0) (edge, identity c n)).2 0 false = false ∧
    (act P (moving.val.hom 0) (edge, identity c n)).2 1 false = true
  rw [freeAt_act, comp_identity]
  exact ⟨rfl, rfl⟩

/-- The three output coordinates still carry a single distinct new label. -/
example : newLabels attached boundary_injective X n output = {edge} := by
  classical
  unfold output
  rw [newLabels_act]
  have hi (p : Fin Y.val.size) :
      attachmentLabel attached boundary_injective (input p) = some edge := by
    have hh := attachmentLabel_new attached boundary_injective freshEdge (identity c n)
    change attachmentLabel attached boundary_injective
      ((component (𝟙 P) c).app n (edge, identity c n)) = some edge at hh
    rw [component_id] at hh
    exact hh
  ext k
  rw [mem_newLabels, Finset.mem_singleton]
  exact ⟨fun ⟨p, hp⟩ ↦ by rw [hi] at hp; exact (Option.some.inj hp).symm,
    fun h ↦ ⟨0, h ▸ hi 0⟩⟩


private abbrev one : Family.NonemptyFamily C := ⟨Family.single c, by decide⟩

private abbrev oneEdge (p : Fin one.val.size) : (P.presheaf.value (one.val.obj p)).obj n :=
  (edge, identity c n)

private theorem oneEdge_labels : newLabels attached boundary_injective one n oneEdge = {edge} := by
  have h := attachmentLabel_new attached boundary_injective freshEdge (identity c n)
  rw [component_id] at h
  ext k
  rw [mem_newLabels, Finset.mem_singleton]
  exact ⟨fun ⟨p, hp⟩ ↦ by
    change attachmentLabel attached boundary_injective (oneEdge p) = some edge at h
    rw [h] at hp
    exact (Option.some.inj hp).symm, fun hh ↦ ⟨0, hh ▸ h⟩⟩

private def firstStageEdge :
    ((filtration attached boundary_injective 1).presheaf.value one).obj n := by
  change (filtrationValue attached boundary_injective 1 one).obj n
  exact ⟨oneEdge, by simp [oneEdge_labels]⟩

/-- At a singleton the positive shift has empty left Kan extension, while the
first stage has an edge outside stage zero. This rules out the indicated
pushout square when the shift has the nonempty envelope as its domain. -/
example
    (ψ : Family.envelopeNonempty C ⟶ Family.envelopeNonempty C)
    (hψ : ∀ Y, 1 < (ψ.obj Y).val.size)
    {M N : SimplicialPresheafDiagram (Family.envelopeNonempty C)}
    (top : (extend ψ).obj M ⟶ (filtration attached boundary_injective 0))
    (left : (extend ψ).obj M ⟶ (extend ψ).obj N)
    (bottom : (extend ψ).obj N ⟶ (filtration attached boundary_injective 1)) :
    ¬ IsPushout top left (filtrationInclusion attached boundary_injective (Nat.zero_le 1))
      bottom := by
  intro sq
  let ev := evaluateAt (C := Family.envelopeNonempty C) one
  let : PreservesColimitsOfShape WalkingSpan ev := by
    change PreservesColimitsOfShape WalkingSpan (valueFunctor (B := Family.envelopeNonempty C) one)
    exact preservesColimitsOfShape_valueFunctor (B := Family.envelopeNonempty C) (J := WalkingSpan) one
  have evaluated := Functor.map_isPushout ((CategoryTheory.evaluation _ (Type)).obj n)
    (Functor.map_isPushout ev sq)
  rcases Types.eq_or_eq_of_isPushout evaluated firstStageEdge with ⟨v, hv⟩ | ⟨z, _⟩
  · change (filtrationValue attached boundary_injective 0 one).obj n at v
    change (component (filtrationInclusion attached boundary_injective (Nat.zero_le 1)) one).app n v =
      firstStageEdge at hv
    simp only [filtrationInclusion, component] at hv
    have hv' : v.val = oneEdge := congrArg Subtype.val hv
    have h := v.property
    rw [hv', oneEdge_labels, Finset.card_singleton] at h
    exact Nat.not_succ_le_zero 0 h
  · exact (shiftExtension_singleton_isEmpty ψ hψ N c n).false z

private abbrev m : SimplexCategoryᵒᵖ := op ⦋2⦌

private def twoLabels (q : Fin 2) : (Δ[1] : SSet.{0}).obj m :=
  SSet.stdSimplex.objMk (SimplexCategory.σ q).toOrderHom

private theorem twoLabels_fresh (q : Fin 2) : twoLabels q ∉ Set.range (b.app m) := by
  rintro ⟨s, hs⟩
  have hb := s.property
  change s.val = twoLabels q at hs
  rw [hs] at hb
  exact hb ((SimplexCategory.epi_iff_surjective (f := SimplexCategory.σ q)).mp inferInstance)

private theorem twoLabels_distinct : Function.Injective twoLabels := by
  intro p q h
  fin_cases p <;> fin_cases q
  · rfl
  · have h' := congrArg (fun s ↦ SSet.stdSimplex.asOrderHom s (1 : Fin 3)) h
    change (0 : Fin 2) = 1 at h'
    exact (by decide : (0 : Fin 2) ≠ 1).elim h'
  · have h' := congrArg (fun s ↦ SSet.stdSimplex.asOrderHom s (1 : Fin 3)) h
    change (1 : Fin 2) = 0 at h'
    exact (by decide : (1 : Fin 2) ≠ 0).elim h'
  · rfl

private abbrev emptyOld : Family C := ⟨0, Fin.elim0⟩

private abbrev pairOfFreshPositions : Family.NonemptyFamily C :=
  attachmentFamily emptyOld c 2 (by decide)

private abbrev pairId : Family.SurjArrow pairOfFreshPositions pairOfFreshPositions m :=
  ⟨Family.arrowId _ _, Function.surjective_id⟩

/-- With no old positions, two distinct fresh labels give a tuple outside stage one.
Swapping them gives the same unordered coefficient simplex. -/
example :
    let v := fun p ↦ act P (pairId.val.hom p)
      (attachmentEntries (i := i) (j := 𝟙 P) emptyOld (by decide : 0 < 2)
        (fun p ↦ Fin.elim0 p) twoLabels (pairId.val.index p))
    ¬ (newLabels attached boundary_injective pairOfFreshPositions m v).card ≤ 1 ∧
      unorderedCoefficients (twoLabels ∘ Equiv.swap (0 : Fin 2) 1) = unorderedCoefficients twoLabels := by
  refine ⟨?_, unorderedCoefficients_perm _ _⟩
  intro h
  apply (notMem_attachmentCoefficientBoundary_iff b _).2
    ⟨Multiset.Nodup.map twoLabels_distinct (Finset.univ : Finset (Fin 2)).nodup, fun l hl ↦ by
      obtain ⟨q, rfl⟩ := (mem_unorderedCoefficients twoLabels).mp hl
      exact twoLabels_fresh q⟩
  exact (attachmentEntries_mem_previous_iff attached boundary_injective 1
    (fun p ↦ Fin.elim0 p) twoLabels pairId).mp h

end HigherToposTheory.EnrichedProductReflection
