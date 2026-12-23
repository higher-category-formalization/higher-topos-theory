module

public import HigherToposTheory.Chapter3.MarkedBergnerCofibrationObjects
public import HigherToposTheory.Chapter3.MarkedDiagramLocalizationSpan
public import HigherToposTheory.Chapter3.MarkedPresheafStrictSharpGluing
public import HigherToposTheory.Chapter3.MarkedPushoutObjectwiseFibrancy
public import HigherToposTheory.Chapter3.MarkedRelativeRefinedExtension

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open HigherToposTheory.JoyalBergner

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096

variable {A B C P : SmallSimplicialCategory.{u}} {i : A ⟶ B} {j : A ⟶ C}
  {l : B ⟶ P} {r : C ⟶ P}

local notation "Dg" => MarkedSimplicialPresheafDiagram

/-- Local diagrams with a common objectwise trivial-fibrant refinement
on the overlap descend along a pushout of two Bergner cofibrations.
Both resulting maps are actual projective trivial fibrations. -/
theorem exists_markedPushoutDesc_of_projectiveTrivialFibration_span
    (s : IsPushout i j l r)
    (hi : weakSaturation.{u} bergnerGenerators i) (hj : weakSaturation.{u} bergnerGenerators j)
    (F : Dg B) (G : Dg C) (W : Dg A)
    (p : W ⟶ (restrict i).obj F) (q : W ⟶ (restrict j).obj G)
    (hp : projectiveTrivialFibrations A p) (hq : projectiveTrivialFibrations A q) :
    ∃ (H : Dg P) (f : (restrict l).obj H ⟶ F) (g : (restrict r).obj H ⟶ G),
      projectiveTrivialFibrations B f ∧ projectiveTrivialFibrations C g := by
  obtain ⟨F', f, hf, hf'⟩ :=
    exists_relativeMarkedRefinement i F W p hi (weakSaturation_bergnerGenerators_injective_obj i hi) hp
  obtain ⟨G', g, hg, hg'⟩ :=
    exists_relativeMarkedRefinement j G W q hj (weakSaturation_bergnerGenerators_injective_obj j hj) hq
  obtain ⟨H, hL, hR⟩ := exists_markedPushoutDesc s F' G' (hf.trans hg.symm)
  exact ⟨H, hL.symm ▸ f, hR.symm ▸ g, hL.symm ▸ hf', hR.symm ▸ hg'⟩

/-- Fibrant local diagrams with a derived isomorphism on the overlap
admit a fibrant glued diagram and actual local trivial fibrations. -/
theorem exists_markedFibrantPushoutDesc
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
      IsFibrant H ∧ projectiveTrivialFibrations B f ∧ projectiveTrivialFibrations C g := by
  obtain ⟨W, p, q, hp, hq, _⟩ := exists_projectiveTrivialFibration_span_of_localization_iso hTA e
  obtain ⟨H, f, g, hf, hg⟩ :=
    exists_markedPushoutDesc_of_projectiveTrivialFibration_span s hi hj F G W p q hp hq
  let : Fibration f := (fibration_iff _).2 (hTB.symm ▸ hf).1
  let : Fibration g := (fibration_iff _).2 (hTC.symm ▸ hg).1
  have hL := isFibrant_of_fibration f
  have hR := isFibrant_of_fibration g
  exact ⟨H, f, g, isFibrant_projective_of_pushoutValues s hF hM H
    ((isFibrant_projective_iff_values hFB hM _).1 hL)
    ((isFibrant_projective_iff_values hFC hM _).1 hR), hf, hg⟩

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
