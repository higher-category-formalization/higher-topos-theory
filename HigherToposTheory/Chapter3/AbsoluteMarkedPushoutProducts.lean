module

public import HigherToposTheory.Chapter3.CartesianPushoutProducts
public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
public import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
import all HigherToposTheory.Chapter3.CartesianPushoutProducts
import all HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences

public section

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MorphismProperty MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private def overPointObjectIso (X : MarkedSSetOver (Δ[0] : SSet.{u})) :
    X ≅ overPointFunctor.obj X.left :=
  Over.isoMk (Iso.refl X.left) (isTerminalSharpPoint.hom_ext _ _)

private theorem absoluteCartesianEquivalences_left_of_overPoint
    {X Y : MarkedSSetOver (Δ[0] : SSet.{u})} (f : X ⟶ Y)
    (h : IsCartesianEquivalence f) : absoluteCartesianEquivalences f.left := by
  let W := cartesianEquivalences (Δ[0] : SSet.{u})
  let a := (overPointObjectIso X).hom
  let b := (overPointObjectIso Y).hom
  have w : a ≫ overPointFunctor.map f.left = f ≫ b := Over.OverMorphism.ext (by
    change 𝟙 _ ≫ f.left = f.left ≫ 𝟙 _
    simp only [Category.comp_id, Category.id_comp])
  change W (overPointFunctor.map f.left)
  exact W.of_precomp a _ (isCartesianEquivalence_of_isIso a)
    (w.symm ▸ W.comp_mem f b h (isCartesianEquivalence_of_isIso b))

/-- The original absolute marked Cartesian classes satisfy the
pushout-product test, using the exterior product over the standard point. -/
theorem absoluteCartesian_pushoutProduct {A B C D : MarkedSSet.{u}}
    {f : A ⟶ B} {g : C ⟶ D} (s : (curriedTensor MarkedSSet).PushoutObjObj f g)
    (hf : cofibrations f) (hg : cofibrations g) :
    cofibrations s.ι ∧
      (absoluteCartesianEquivalences f ∨ absoluteCartesianEquivalences g →
        absoluteCartesianEquivalences s.ι) := by
  let a := overPointFunctor.map f
  let b := overPointFunctor.map g
  let q := exteriorPushoutProduct a b
  let t : (curriedTensor MarkedSSet).PushoutObjObj f g := exteriorPushoutProductForget a b
  let e := s.isPushout.isoIsPushout _ _ t.isPushout
  have he : s.ι = e.hom ≫ t.ι := by
    apply s.hom_ext
    · rw [← Category.assoc, s.isPushout.inl_isoIsPushout_hom, s.inl_ι, t.inl_ι]
    · rw [← Category.assoc, s.isPushout.inr_isoIsPushout_hom, s.inr_ι, t.inr_ι]
  let E : Arrow.mk s.ι ≅ Arrow.mk t.ι := Arrow.isoMk e (Iso.refl _) (by
    change e.hom ≫ t.ι = s.ι ≫ 𝟙 _
    rw [Category.comp_id, he])
  obtain ⟨hC, hW⟩ := cartesian_pushoutProduct a b hf hg
  refine ⟨(cofibrations.arrow_mk_iso_iff E).2 hC, fun h ↦ ?_⟩
  have hw : IsCartesianEquivalence q.ι := hW h
  let S := pointProductIso (Δ[0] : SSet.{u})
  let a' := (Over.map (sharp.map S.hom)).map q.ι
  have hw' : IsCartesianEquivalence a' := (isCartesianEquivalence_map_baseIso_iff S q.ι).2 hw
  have ht' := absoluteCartesianEquivalences_left_of_overPoint a' hw'
  rw [show a'.left = q.ι.left from Over.map_map_left] at ht'
  have ht : absoluteCartesianEquivalences t.ι := ht'
  have hE : absoluteCartesianEquivalences e.hom :=
    isCartesianEquivalence_of_isIso (overPointFunctor.map e.hom)
  exact he.symm ▸ absoluteCartesianEquivalences.comp_mem _ _ hE ht

end

end HigherToposTheory.MarkedSSet
