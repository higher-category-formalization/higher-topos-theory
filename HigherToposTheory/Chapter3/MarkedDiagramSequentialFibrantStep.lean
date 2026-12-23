module

public import HigherToposTheory.Chapter3.MarkedPushoutFibrantDescentExact

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open HigherToposTheory.JoyalBergner

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "Dg" => MarkedSimplicialPresheafDiagram

/-- A coherent successor in an inverse system of fibrant marked diagrams.
The higher object is replaced by a projective trivial fibration and the
map to the already fixed earlier object is a projective trivial
fibration. The successor realizes the chosen localized isomorphism. -/
theorem exists_markedSequentialFibrantStep
    {A B : SmallSimplicialCategory.{u}} (i : A ⟶ B)
    (hi : weakSaturation.{u} bergnerGenerators i)
    [ModelCategory (Dg A)] [ModelCategory (Dg B)]
    (hTA : trivialFibrations (Dg A) = projectiveTrivialFibrations A)
    (hTB : trivialFibrations (Dg B) = projectiveTrivialFibrations B)
    (F : Dg A) (G : Dg B)
    [IsFibrant F] [IsFibrant G] [IsFibrant ((restrict i).obj G)]
    (e : (weakEquivalences (Dg A)).Q.obj F ≅ (weakEquivalences (Dg A)).Q.obj ((restrict i).obj G)) :
    ∃ (H : Dg B) (r : H ⟶ G) (t : (restrict i).obj H ⟶ F),
      IsFibrant H ∧ projectiveTrivialFibrations B r ∧ projectiveTrivialFibrations A t ∧
      (weakEquivalences (Dg A)).Q.map t ≫ e.hom =
        (weakEquivalences (Dg A)).Q.map ((restrict i).map r) := by
  obtain ⟨W, p, q, hp, hq, h⟩ := exists_projectiveTrivialFibration_span_of_localization_iso hTA e
  obtain ⟨H, r, w, hr, hw⟩ := exists_relativeMarkedRefinement_exact i G W q hi
    (weakSaturation_bergnerGenerators_injective_obj i hi) hq
  let t := eqToHom w ≫ p
  have ht : projectiveTrivialFibrations A t := by
    change projectiveTrivialFibrations A (eqToHom w ≫ p)
    cases w
    rw [eqToHom_refl, Category.id_comp]
    exact hp
  let : Fibration r := (fibration_iff _).2 (hTB.symm ▸ hr).1
  refine ⟨H, r, t, isFibrant_of_fibration r, hr, ht, ?_⟩
  let Q := (weakEquivalences (Dg A)).Q
  change Q.map t ≫ e.hom = Q.map ((restrict i).map r)
  have htp : eqToHom w.symm ≫ t = p := by
    change eqToHom w.symm ≫ eqToHom w ≫ p = p
    rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  apply (cancel_epi (Q.map (eqToHom w.symm))).1
  rw [← Category.assoc, ← Q.map_comp, ← Q.map_comp, htp, hw]
  exact h

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
