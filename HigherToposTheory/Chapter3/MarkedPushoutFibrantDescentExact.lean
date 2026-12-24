module

public import HigherToposTheory.Chapter3.MarkedPushoutFibrantDescent
public import HigherToposTheory.Chapter3.MarkedRestrictionObjectComposition

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open HigherToposTheory.JoyalBergner

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {A B C P : SmallSimplicialCategory.{u}} {i : A ⟶ B} {j : A ⟶ C}
  {l : B ⟶ P} {r : C ⟶ P}

local notation "Dg" => MarkedSimplicialPresheafDiagram

private theorem restrict_overlap_transport {A₀ B₀ : SmallSimplicialCategory.{u}} (k : A₀ ⟶ B₀)
    {X Y Z : Dg B₀} (e : X = Y) (f : Y ⟶ Z) {W : Dg A₀} (d : (restrict k).obj Y = W) :
    eqToHom ((congrArg (restrict k).obj e).trans d).symm ≫ (restrict k).map (eqToHom e ≫ f) =
      eqToHom d.symm ≫ (restrict k).map f := by
  subst Y
  simp only [eqToHom_refl, Category.id_comp]

/-- The glued diagram and its original comparison maps realize the
specified exact span of trivial fibrations over the overlap. -/
theorem exists_markedPushoutDesc_realizing_span
    (s : IsPushout i j l r)
    (hi : weakSaturation.{u} bergnerGenerators i) (hj : weakSaturation.{u} bergnerGenerators j)
    (F : Dg B) (G : Dg C) (W : Dg A)
    (p : W ⟶ (restrict i).obj F) (q : W ⟶ (restrict j).obj G)
    (hp : projectiveTrivialFibrations A p) (hq : projectiveTrivialFibrations A q) :
    ∃ (H : Dg P) (f : (restrict l).obj H ⟶ F) (g : (restrict r).obj H ⟶ G)
      (a : (restrict i).obj ((restrict l).obj H) = W)
      (b : (restrict j).obj ((restrict r).obj H) = W),
      projectiveTrivialFibrations B f ∧ projectiveTrivialFibrations C g ∧
        eqToHom a.symm ≫ (restrict i).map f = p ∧ eqToHom b.symm ≫ (restrict j).map g = q := by
  obtain ⟨F', f, hf, hf', hfp⟩ :=
    exists_relativeMarkedRefinement_exact i F W p hi
      (weakSaturation_bergnerGenerators_injective_obj i hi) hp
  obtain ⟨G', g, hg, hg', hgq⟩ :=
    exists_relativeMarkedRefinement_exact j G W q hj
      (weakSaturation_bergnerGenerators_injective_obj j hj) hq
  obtain ⟨H, hL, hR⟩ := exists_markedPushoutDesc s F' G' (hf.trans hg.symm)
  have hL' : projectiveTrivialFibrations B (eqToHom hL ≫ f) := by
    cases hL
    rw [eqToHom_refl, Category.id_comp]
    exact hf'
  have hR' : projectiveTrivialFibrations C (eqToHom hR ≫ g) := by
    cases hR
    rw [eqToHom_refl, Category.id_comp]
    exact hg'
  refine ⟨H, eqToHom hL ≫ f, eqToHom hR ≫ g,
    (congrArg (restrict i).obj hL).trans hf, (congrArg (restrict j).obj hR).trans hg,
    hL', hR', ?_, ?_⟩
  · exact (restrict_overlap_transport i hL f hf).trans hfp
  · exact (restrict_overlap_transport j hR g hg).trans hgq

/-- Finite marked object descent realizes the given *localized* overlap
isomorphism on the original restriction maps, as well as giving a
fibrant object with projective trivial fibrations to the local diagrams. -/
theorem exists_markedFibrantPushoutDesc_realizing_iso
    (s : IsPushout i j l r)
    (hi : weakSaturation.{u} bergnerGenerators i) (hj : weakSaturation.{u} bergnerGenerators j)
    [ModelCategory MarkedSSet.{u}] [ModelCategory (Dg A)] [ModelCategory (Dg B)]
    [ModelCategory (Dg C)] [ModelCategory (Dg P)]
    (hM : fibrations MarkedSSet.{u} =
      (MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    (hF : fibrations (Dg P) = projectiveFibrations P)
    (hTA : trivialFibrations (Dg A) = projectiveTrivialFibrations A)
    (hTB : trivialFibrations (Dg B) = projectiveTrivialFibrations B)
    (hTC : trivialFibrations (Dg C) = projectiveTrivialFibrations C)
    (hFB : fibrations (Dg B) = projectiveFibrations B)
    (hFC : fibrations (Dg C) = projectiveFibrations C)
    (F : Dg B) (G : Dg C) [IsFibrant F] [IsFibrant G]
    [IsFibrant ((restrict i).obj F)] [IsFibrant ((restrict j).obj G)]
    (e : (weakEquivalences (Dg A)).Q.obj ((restrict i).obj F) ≅
      (weakEquivalences (Dg A)).Q.obj ((restrict j).obj G)) :
    ∃ (H : Dg P) (f : (restrict l).obj H ⟶ F) (g : (restrict r).obj H ⟶ G),
      IsFibrant H ∧ projectiveTrivialFibrations B f ∧ projectiveTrivialFibrations C g ∧
        (weakEquivalences (Dg A)).Q.map ((restrict i).map f) ≫ e.hom =
          (weakEquivalences (Dg A)).Q.map (eqToHom (restrict_obj_pushout_overlap s H)) ≫
            (weakEquivalences (Dg A)).Q.map ((restrict j).map g) := by
  obtain ⟨W, p, q, hp, hq, hW⟩ := exists_projectiveTrivialFibration_span_of_localization_iso hTA e
  obtain ⟨H, f, g, a, b, hf, hg, ha, hb⟩ :=
    exists_markedPushoutDesc_realizing_span s hi hj F G W p q hp hq
  let : Fibration f := (fibration_iff _).2 (hTB.symm ▸ hf).1
  let : Fibration g := (fibration_iff _).2 (hTC.symm ▸ hg).1
  have hL := isFibrant_of_fibration f
  have hR := isFibrant_of_fibration g
  have hP := isFibrant_projective_of_pushoutValues s hF hM H
    ((isFibrant_projective_iff_values hFB hM _).1 hL)
    ((isFibrant_projective_iff_values hFC hM _).1 hR)
  refine ⟨H, f, g, hP, hf, hg, ?_⟩
  let L := (weakEquivalences (Dg A)).Q
  let c := eqToHom (restrict_obj_pushout_overlap s H)
  change L.map ((restrict i).map f) ≫ e.hom = L.map c ≫ L.map ((restrict j).map g)
  have hc : eqToHom a.symm ≫ c = eqToHom b.symm := by
    dsimp only [c]
    rw [eqToHom_trans]
  apply (cancel_epi (L.map (eqToHom a.symm))).1
  rw [← Category.assoc, ← Category.assoc, ← L.map_comp, ← L.map_comp, ha, hc, ← L.map_comp, hb]
  exact hW

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
