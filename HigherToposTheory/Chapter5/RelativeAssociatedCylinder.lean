module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import all HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import all HigherToposTheory.Chapter5.AssociatedRelativeOvercategory

/-!
# Extending associated cylinders relative to a subdiagram

Relative form of the construction in HTT Proposition 5.2.1.4. The extending
functor on the far fiber is an output, but its restriction and the restriction
of the entire witnessing cylinder are prescribed strictly.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.IntervalCorrespondence

noncomputable section

variable {C D A B : SSet.{u}} (M : IntervalCorrespondence C D)

open AssociatedRelativeOvercategory in
/-- Extend a Cartesian cylinder with fixed final diagram. -/
theorem exists_relative_cartesianCylinder [IsIso M.source]
    (hp : IsCartesianFibration M.projection) (j : A ⟶ B) [Mono j]
    (f : B ⟶ D) (g : A ⟶ C)
    (K : M.Cylinder (g ≫ M.sourceInclusion) (j ≫ f ≫ M.targetInclusion))
    (hK : ∀ a, IsCartesianEdge M.projection (intervalEdge a ≫ K.hom)) :
    ∃ (G : B ⟶ C) (L : M.Cylinder (G ≫ M.sourceInclusion) (f ≫ M.targetInclusion)),
      j ≫ G = g ∧ j ▷ Δ[1] ≫ L.hom = K.hom ∧
      ∀ b, IsCartesianEdge M.projection (intervalEdge b ≫ L.hom) := by
  let a := sectionsOfFamily hp K.hom K.over hK
  have ha : a ≫ sectionEvaluation hp 1 = j ≫ f ≫ M.target := by
    apply fiberHom_ext
    rw [Category.assoc, Category.assoc, Category.assoc, sectionEvaluation_fst,
      family_sectionsOfFamily]
    exact K.atTarget
  have h0 : a ≫ sectionEvaluation hp 0 = g ≫ M.source := by
    apply fiberHom_ext
    rw [Category.assoc, Category.assoc, sectionEvaluation_fst, family_sectionsOfFamily]
    exact K.atSource
  let sq : CommSq a j (sectionEvaluation hp 1) (f ≫ M.target) := ⟨ha⟩
  let : HasLiftingProperty j (sectionEvaluation hp 1) :=
    sectionEvaluation_final_rlp hp j (MorphismProperty.monomorphisms.infer_property j)
  let G := sq.lift ≫ sectionEvaluation hp 0 ≫ inv M.source
  refine ⟨G, ⟨sectionFamily hp sq.lift, sectionFamily_over hp sq.lift, ?_, ?_⟩,
    ?_, ?_, sectionFamily_cartesian hp sq.lift⟩
  · rw [← sectionEvaluation_fst]
    simp only [G, sourceInclusion, Category.assoc, IsIso.inv_hom_id_assoc]
  · rw [← sectionEvaluation_fst, ← Category.assoc, sq.fac_right, Category.assoc]
  · dsimp only [G]
    rw [← Category.assoc, sq.fac_left, ← Category.assoc, h0, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  · change j ▷ Δ[1] ≫ sectionFamily hp sq.lift = _
    rw [← family_precomp, sq.fac_left, family_sectionsOfFamily]

private theorem oppositePrism_natural (j : A ⟶ B) :
    opFunctor.map j ▷ Δ[1] ≫ (oppositePrismIso B).hom =
      (oppositePrismIso A).hom ≫ opFunctor.map (j ▷ Δ[1]) := by
  let : PreservesLimits opFunctor := SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  apply BinaryFan.IsLimit.hom_ext
    (isLimitCartesianMonoidalCategoryOfPreservesLimits opFunctor B (Δ[1] : SSet.{u}))
  · change _ ≫ opFunctor.map (fst B Δ[1]) = _ ≫ opFunctor.map (fst B Δ[1])
    rw [Category.assoc, oppositePrismIso_hom_fst, whiskerRight_fst, Category.assoc,
      ← Functor.map_comp, whiskerRight_fst, Functor.map_comp, oppositePrismIso_hom_fst_assoc]
  · change _ ≫ opFunctor.map (snd B Δ[1]) = _ ≫ opFunctor.map (snd B Δ[1])
    rw [Category.assoc, oppositePrismIso_hom_snd, whiskerRight_snd_assoc, Category.assoc,
      ← Functor.map_comp, whiskerRight_snd, oppositePrismIso_hom_snd]

set_option backward.isDefEq.respectTransparency false in
/-- Extend a coCartesian cylinder with fixed initial diagram. This preserves
all simplices of the given cylinder, not only its component edges. -/
theorem exists_relative_cocartesianCylinder [IsIso M.target]
    (hp : IsCocartesianFibration M.projection) (j : A ⟶ B) [Mono j]
    (f : B ⟶ C) (g : A ⟶ D)
    (K : M.Cylinder (j ≫ f ≫ M.sourceInclusion) (g ≫ M.targetInclusion))
    (hK : ∀ a, IsCocartesianEdge M.projection (intervalEdge a ≫ K.hom)) :
    ∃ (G : B ⟶ D) (L : M.Cylinder (f ≫ M.sourceInclusion) (G ≫ M.targetInclusion)),
      j ≫ G = g ∧ j ▷ Δ[1] ≫ L.hom = K.hom ∧
      ∀ b, IsCocartesianEdge M.projection (intervalEdge b ≫ L.hom) := by
  let : opFunctor.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : IsIso M.opposite.source := by
    change IsIso (opFunctor.map M.target ≫ (oppositeFiberIso M.projection 1).hom)
    infer_instance
  let K' : M.opposite.Cylinder (opFunctor.map g ≫ M.opposite.sourceInclusion)
      (opFunctor.map j ≫ opFunctor.map f ≫ M.opposite.targetInclusion) :=
    ⟨K.opposite.hom, K.opposite.over,
      by rw [K.opposite.atSource, Functor.map_comp, opposite_sourceInclusion],
      by rw [K.opposite.atTarget, Functor.map_comp, Functor.map_comp, opposite_targetInclusion]⟩
  have hK' (a : A.op _⦋0⦌) : IsCartesianEdge M.opposite.projection (intervalEdge a ≫ K'.hom) := by
    change IsCartesianEdge (oppositeProjection M.projection) (intervalEdge a ≫ K.opposite.hom)
    rw [K.opposite_edge]
    exact (isCartesianEdge_oppositeProjection_iff _ _).2 (hK _)
  obtain ⟨G', L', hj, hL, hc⟩ := M.opposite.exists_relative_cartesianCylinder
    (M.isCartesianFibration_opposite_iff.2 hp) _ _ _ K' hK'
  obtain ⟨G, rfl⟩ := Functor.Full.map_surjective (F := opFunctor) G'
  let L : M.opposite.Cylinder (opFunctor.map (G ≫ M.targetInclusion))
      (opFunctor.map (f ≫ M.sourceInclusion)) :=
    ⟨L'.hom, L'.over,
      by rw [L'.atSource, Functor.map_comp, opposite_sourceInclusion],
      by rw [L'.atTarget, Functor.map_comp, opposite_targetInclusion]⟩
  refine ⟨G, L.ofOpposite, ?_, ?_, fun b ↦ ?_⟩
  · apply opFunctor.map_injective
    rw [Functor.map_comp, hj]
  · apply opFunctor.map_injective
    apply (cancel_epi (oppositePrismIso A).hom).1
    rw [Functor.map_comp, ← Category.assoc, ← oppositePrism_natural, Category.assoc]
    change opFunctor.map j ▷ Δ[1] ≫ L.ofOpposite.opposite.hom = K.opposite.hom
    rw [Cylinder.opposite_ofOpposite]
    exact hL
  · apply (isCartesianEdge_oppositeProjection_iff M.projection _).1
    have he := L.ofOpposite.opposite_edge (opObjEquiv.symm b)
    rw [Equiv.apply_symm_apply, Cylinder.opposite_ofOpposite] at he
    rw [← he]
    exact hc _

end

end HigherToposTheory.IntervalCorrespondence
